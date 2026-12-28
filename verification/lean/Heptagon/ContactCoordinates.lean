module

public import Heptagon.ContactGeometry

@[expose] public section

/- The short-edge coordinates in both directions. An arbitrary valid
   choice, including either choice at a tie, yields feasible linear
   constraints. Conversely every feasible beam has the geometric
   transfer, including at the closed cutoff. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

def displacement (A B : Set ℂ) := vec (point A) (point B)

def ray (A B : Set ℂ) (s : Choice) : Beam :=
  ⟨s.g,s.z,dir (Heptagon.arg (point A) (point B)-s.e)⟩

def normalProjection (A B : Set ℂ) (ε : ℝ) : ℝ :=
  proj (direction A B - ε) (edge A B)

theorem normalProjection_eq (A B : Set ℂ) (ε : ℝ) :
    normalProjection A B ε = length A B * cos ε := by
  have hu : cos ε = cos (direction A B) * cos (direction A B - ε)
      + sin (direction A B) * sin (direction A B - ε) := by
    rw [← cos_sub,sub_sub_cancel]
  have hl : length A B = ‖edge A B‖ := by rw [length,edge,dist_comm,dist_eq_norm]
  rw [normalProjection,proj,hl,hu,mul_add,← mul_assoc,← mul_assoc]
  unfold direction
  rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  ring

variable {A B : Set ℂ} {s : Choice} {g : Bool} {z ε : ℝ}

theorem normal_lift (ha : UnitCopy A) (hb : UnitCopy B)
    (hd : Disjoint (interior A) (interior B))
    (h : Selection A B g z ε) :
    Same (Heptagon.arg (point A) (point B)-ε) (if g then normalAngle B+π else normalAngle A) :=
  ((direction_same (centers_ne ha hb hd)).symm.sub (Same.refl ε)).trans
    ((selection_iff ha hb).mp h).source

private theorem support (ha : UnitCopy A) (hb : UnitCopy B)
    (hd : Disjoint (interior A) (interior B))
    (h : Selection A B g z ε) : height z ≤ length A B * cos ε := by
  let ω (p : Pt) : ℝ := if p = point A then normalAngle A else normalAngle B
  have hn := centers_ne ha hb hd
  have ea : ω (point A) = normalAngle A := ite_eq_left rfl
  have eb : ω (point B) = normalAngle B := ite_eq_right hn.symm
  have ap : Nonoverlap ω (point A) (point B) := by
    rw [← clear_iff,ea,eb,← ha.place,← hb.place]
    exact hd
  have ph := (admissible_iff.mp ((selection_iff ha hb).mp h)).lift
    ((direction_same hn).sub (Same.refl _)) (((direction_same hn).add (Same.refl π)).sub (Same.refl _))
  have clear := ap.along hn
  rw [phaseA,phaseB,ea,eb] at clear
  rw [length_eq]
  exact ph.support clear

structure PhysicalBeam (A B : Set ℂ) (s : Choice) : Prop where
  source : (ray A B s).Source (normalAngle A) (normalAngle B)
  fits : (ray A B s).Fits (displacement A B)
  axial : (ray A B s).a (displacement A B) = normalProjection A B s.e
  paid : (ray A B s).credit (displacement A B) = shortTransfer A B

theorem physical (ha : UnitCopy A) (hb : UnitCopy B)
    (hd : Disjoint (interior A) (interior B)) (hl : length A B ≤ cut)
    (h : Selection A B s.g s.z s.e) : PhysicalBeam A B s := by
  have hm := (selection_iff ha hb).mp h
  have hn := centers_ne ha hb hd
  let n := Heptagon.arg (point A) (point B)-s.e
  have hp : (ray A B s).Source (normalAngle A) (normalAngle B) :=
    ⟨hm.range,hm.phase,n,rfl,normal_lift ha hb hd h⟩
  have he : Heptagon.arg (point A) (point B)-n = s.e := by unfold n; ring
  have hx : (ray A B s).a (displacement A B) = length A B*cos s.e := by
    rw [Beam.a,displacement,vec_arg hn,dot_smul,show (ray A B s).N = dir n from rfl,
      dot_dir,he,length_eq]
  have hy : (ray A B s).y (displacement A B) = length A B*sin s.e := by
    rw [Beam.y,displacement,vec_arg hn,cross_smul,show (ray A B s).N = dir n from rfl,
      cross_dir,he,length_eq]
  have hr (x : ℝ) : (ray A B s).blade x (displacement A B) = length A B*sin (s.e-x) := by
    rw [Beam.blade,hx,hy,sin_sub]
    ring
  have ho : s.e ∈ Icc (lo s.g s.z) (hi s.g s.z) := (admissible_iff.mp hm).offset
  have hp' : 0 ≤ length A B := dist_nonneg
  refine ⟨hp,⟨?_,?_,?_,?_⟩,hx.trans (normalProjection_eq _ _ _).symm,?_⟩
  · rw [hx]
    exact support ha hb hd h
  · rw [Beam.left,hr]
    apply mul_nonneg hp'
    apply sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ho.1)
    change s.e-lo s.g s.z ≤ π
    linarith [ho.2,ShortEdge.width s.g s.z,t_pos,t_seven]
  · rw [Beam.right,hr]
    apply mul_nonpos_of_nonneg_of_nonpos hp'
    apply sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr ho.2)
    change -π ≤ s.e-hi s.g s.z
    linarith [ho.1,ShortEdge.width s.g s.z,t_pos,t_seven]
  · rw [displacement,vec_len,← length_eq]
    exact pow_le_pow_left₀ hp' hl 2
  · rw [Beam.credit,hy,short_formula ha hb h,transverse_eq]
    rfl

theorem length_of_meet (ha : UnitCopy A) (hb : UnitCopy B) (hm : (A ∩ B).Nonempty) :
    length A B ≤ 2 := by
  obtain ⟨x,hx,hy⟩ := hm
  rw [ha.place] at hx
  rw [hb.place] at hy
  have hp := Metric.mem_closedBall.mp (copy_disk _ _ hx)
  have hq := Metric.mem_closedBall.mp (copy_disk _ _ hy)
  rw [length,center,center]
  linarith only [hp,hq,dist_triangle_left (point A).asC (point B).asC x]

/-- The short branch uses the same supporting equality at the cutoff.
    Either allowed normal at a tie detects exactly the same contacts. -/
theorem Selection.contact_iff (h : Selection A B g z ε) (ha : UnitCopy A) (hb : UnitCopy B)
    (hd : Disjoint (interior A) (interior B)) (hl : length A B ≤ cut) :
    (A ∩ B).Nonempty ↔ normalProjection A B ε = u + cos (t*z) := by
  have h' := physical (s := ⟨g,z,ε⟩) ha hb hd hl h
  have he := (Beam.separation h'.source h'.fits).2
  rw [← ha.place,← hb.place] at he
  exact he.trans (by rw [← h'.axial]; rfl)

variable {p q : Pt} {a b : ℝ} {f : Beam}

private theorem axis_arg (hs : f.Source a b) (he : f.Fits (vec p q)) (hne : p ≠ q) :
    Same (Heptagon.arg p q - f.eps (vec p q)) (if f.g then b+π else a) := by
  obtain ⟨n,hn,hm⟩ := hs.normal
  apply Same.trans _ hm
  have hl := Beam.eps_lift hs he hn
  rw [mag_vec] at hl
  have h : len p q • dir (Heptagon.arg p q) =
      len p q • dir (n+f.eps (vec p q)) := (vec_arg hne).symm.trans hl
  have hx := congrArg (dot (dir (Heptagon.arg p q))) h
  rw [dot_smul,dot_smul,dir_unit,dot_dir] at hx
  have hc := (mul_left_cancel₀ (len_pos hne).ne' hx).symm
  obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp hc
  exact ⟨-7*k,by push_cast; linarith [congrArg (fun x : ℝ => (k:ℝ)*x) t_seven]⟩

/-- The converse direction needed for the minimization. Every
    competitor in a closed angular region represents an actual
    short pair, with precisely the value charged to that pair. -/
theorem realize_beam (ea : A = closedCopy a p) (eb : B = closedCopy b q)
    (hs : f.Source a b) (he : f.Fits (vec p q)) :
    Disjoint (interior A) (interior B) ∧ length A B ≤ cut ∧
    shortTransfer A B = f.credit (vec p q) := by
  have ha := unitCopy_iff.mpr ⟨p,a,ea⟩
  have hb := unitCopy_iff.mpr ⟨q,b,eb⟩
  obtain ⟨ep,ap⟩ := ha.parameters ea
  obtain ⟨eq,aq⟩ := hb.parameters eb
  have hd : Disjoint (interior A) (interior B) := by
    rw [ea,eb]
    exact (Beam.separation hs he).1
  have hl : length A B = mag (vec p q) := by rw [length_eq,ep,eq,mag_vec]
  refine ⟨hd,hl.trans_le (Beam.lengths hs he).2,?_⟩
  have hn := centers_ne ha hb hd
  have hφ := direction_same hn
  rw [ep,eq] at hn hφ
  have hm : Admissible A B f.g f.z (f.eps (vec p q)) := by
    refine ⟨hs.z_unit,hs.phase.trans (ap.symm.sub aq.symm),?_,Beam.off_bound hs he⟩
    apply (hφ.sub (Same.refl _)).trans
    apply (axis_arg hs he hn).trans
    split
    · exact aq.symm.add (Same.refl π)
    · exact ap.symm
  rw [short_formula ha hb ((selection_iff ha hb).mpr hm),transverse_eq,hl,
    Beam.credit,(Beam.coords hs he).2]
  rfl

end
end Pessimal.Seven.Three
