// Split a proposed tree into subtrees suitable for parallel kernel checks.
// This is scheduling code. The proof terms recompute all parameter boxes.
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace fs = std::filesystem;
using namespace std;
using U = uint32_t;
using Byte = unsigned char;
vector<Byte> raw;
struct Node {
    U start, end, right, rows, leaves;
};
vector<Node> nodes;
size_t pos;
U part, nextPiece=0, nextFile=0, limit, partLimit, width;
vector<Byte> path;
ofstream todo, out, mapfile;
U fileRows, filePieces, fileLeaves;
unsigned long long rows=0, leaves=0, allNodes=0;
const string common="module\npublic import Certificate.Tree\n";
const string meta="meta import Emit\nmeta import Lean\n\n"
    "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
    "set_option Elab.async false\n\n";
void word(ostream& f,U x) {
    for(int i=0;i<4;i++) f.put(Byte(x>>(8*i)));
}
U readNode() {
    U k=nodes.size();
    nodes.emplace_back();
    U start=pos, code=raw.at(pos++), right=0, n=0, l=1;
    if (code>0&&code<8) {
        U left=readNode(); right=readNode();
        n=nodes[left].rows+nodes[right].rows;
        l=nodes[left].leaves+nodes[right].leaves;
    } else if(code) {
        if(code>19) throw runtime_error("unexpected leaf size");
        n=code-7;
        for(U j=0;j<n;j++) pos+=raw.at(pos)==2?6:33;
    }
    if(pos>raw.size()||pos>UINT32_MAX)throw runtime_error("bad size");
    nodes[k]={start,U(pos),right,n,l};
    return k;
}
string blockName(U id){return "B"+to_string(id);}
string rootName(U id){return "R"+to_string(id);}
void finish() {
    if(!out.is_open())return;
    out.close();
    todo<<nextFile-1<<" "<<part<<" "<<fileRows<<" "<<fileLeaves<<" "<<filePieces<<"\n";
    rows+=fileRows;leaves+=fileLeaves;
}
void beginFile() {
    string t=blockName(nextFile++);
    ofstream f("Blocks/"+t+".lean");
    f<<common<<meta<<"run_cmd Lean.Elab.Command.liftCoreM <| PackingProof.emitFile \"Data/"<<t<<".bin\" "<<width<<"\n";
    out.open("Data/"+t+".bin", ios::binary);
    fileRows=0;filePieces=0;fileLeaves=0;
}
void visit(U id) {
    const auto &b=nodes.at(id);
    if(b.rows<=partLimit&&b.leaves<=partLimit) {
        if(!out.is_open() || fileRows+b.rows>limit || fileLeaves+b.leaves>limit) {
            finish();beginFile();
        }
        U name=nextPiece++;
        mapfile.put(0); word(mapfile,name);
        word(out,name);out.put(Byte(part));out.put(Byte(path.size()));
        for(auto z:path)out.put(z);
        out.write((char*)raw.data()+b.start,b.end-b.start);
        fileRows+=b.rows;fileLeaves+=b.leaves;filePieces++;
    } else {
        U code=raw.at(b.start);
        if(!code||code>7||path.size()>=150)throw runtime_error("tree partition");
        mapfile.put(Byte(code));
        path.push_back(Byte(code-1));visit(id+1);
        path.back()+=8;visit(b.right);
        path.pop_back();
    }
}
void partitionRoot(U p) {
    part=p;
    nodes.clear();
    U root=readNode();
    allNodes+=nodes.size();
    string r=rootName(part);
    mapfile.open("Data/"+r+".bin",ios::binary);
    U first=nextFile;
    visit(root);
    finish();
    mapfile.close();
    ofstream f("Blocks/"+r+".lean");
    f<<common;
    for(U i=first;i<nextFile;i++)f<<"public import Blocks."<<blockName(i)<<"\n";
    f<<meta<<"run_cmd Lean.Elab.Command.liftCoreM <| PackingProof.mergeFile \"Data/"<<r<<".bin\" "<<part<<"\n";
    f<<"#print axioms closedRange"<<part<<"\n";
    cerr<<"part "<<part<<" first="<<first<<" stop="<<nextFile
        <<" rows="<<nodes[root].rows<<" leaves="<<nodes[root].leaves<<"\n";
}
int main(int argc,char** argv){
    if(argc<2){cerr<<"slices RECORD-DIRECTORY [rows-per-file rows-per-piece batch-size [octagon]]\n";return 1;}
    limit=argc>2?stoul(argv[2]):42000;
    partLimit=argc>3?stoul(argv[3]):4600;
    width=argc>4?stoul(argv[4]):48;
    fs::create_directories("Blocks");
    fs::create_directories("Data");
    out.exceptions(ios::badbit | ios::failbit);
    mapfile.exceptions(ios::badbit | ios::failbit);
    todo.open("jobs.txt");
    for(U i=0;i<16;i++) {
        string name=string(argv[1])+"/"+to_string(i)+".bin";
        ifstream f(name,ios::binary);
        raw.resize(fs::file_size(name));
        if(!f.read((char*)raw.data(),raw.size()))throw runtime_error("incomplete file");
        pos=0;
        if(i==0) {
            partitionRoot(16);
            if(argc==6 && string(argv[5])=="octagon")break;
        }
        else {nodes.clear();readNode();}
        partitionRoot(i);
        if(pos!=raw.size())throw runtime_error("unexpected suffix");
    }
    cerr<<"blocks="<<nextFile<<" pieces="<<nextPiece<<" nodes="<<allNodes
        <<" leaves="<<leaves<<" rows="<<rows<<"\n";
}
