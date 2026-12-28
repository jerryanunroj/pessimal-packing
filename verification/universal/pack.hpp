// Simplex pivots for the nonnegative weights of the paper's linear
// program. Stop early when the objective reaches a proposed threshold.
// Only a separately checked weighted inequality can exclude a box.
struct Pricing {
    static constexpr int n=12;
    int selected[n];double mult[n];
    double solve(const Test* rows,int m,double goal,int steps=32){
        // 12 binding shifts, slack columns implicit
        double inv[n][n]={},rhs[n],cost[n]={};
        for(int i=0;i<n;i++){inv[i][i]=1;rhs[i]=1;selected[i]=-1-i;mult[i]=0;}
        double score=0;
        for(int iter=0;iter<steps;iter++){
            double price[n]={};
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)price[j]+=cost[i]*inv[i][j];
            int best=-100;double red=1.e-10;
            for(int i=0;i<n;i++)if(-price[i]>red){best=-1-i;red=-price[i];}
            for(int k=0;k<m;k++){
                auto &r=rows[k];double s=0;
                for(int j=0;j<n;j++)s+=r.m[j]*price[j];
                double val=r.v-s;
                if(val>red){best=k;red=val;}
            }
            if(best==-100)break;
            int leave=-1;double h[n],z=1.e20;
            for(int i=0;i<n;i++){
                double v=0;
                if(best>=0)for(int j=0;j<n;j++)v+=inv[i][j]*rows[best].m[j];
                else v=inv[i][-1-best];
                h[i]=v;
                if(v>1.e-10 && rhs[i]<v*z){z=rhs[i]/v;leave=i;}
            }
            if(leave<0||z< -1.e-6)return 0.;
            for(int j=0;j<n;j++)inv[leave][j]/=h[leave];
            rhs[leave]=z;
            cost[leave]=best<0?0:rows[best].v;
            selected[leave]=best;
            for(int i=0;i<n;i++)if(i!=leave){
                for(int j=0;j<n;j++)inv[i][j]-=h[i]*inv[leave][j];
                rhs[i]-=h[i]*z;
            }
            score+=z*red;
            if(score>goal+1.e-7)break;
        }
        for(int i=0;i<n;i++)mult[i]=max(0.,rhs[i]);
        return score;
    }
};
