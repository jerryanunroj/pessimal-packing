module

public import KernelH.Certificate

@[expose] public section
namespace Heptagon.ShortEdge
namespace Table
noncomputable section

private theorem realize {r : Tile} {a b c : Pose} (hv : r.verify = true) (p : Bary)
    (ha : 0 < a.x) (hb : 0 < b.x) (hc : 0 < c.x) (hp : p.ok)
    (ea : r.a.pose p = a) (eb : r.b.pose p = b) (ec : r.c.pose p = c) : Cert a b c := by
  subst a b c
  exact Tile.sound hv hp ha hb hc

theorem case333 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = -2)
    (h0 : (0:ℝ) < 3+b) (h1 : (0:ℝ) < 3+c) (h2 : (0:ℝ) < 3+a) :
    Cert ⟨false,a,3+b⟩ ⟨false,b,3+c⟩ ⟨false,c,3+a⟩ := by
  rw [abs_le] at ha hb hc
  apply realize t333_0_ok ⟨1+a,1+b,1+c⟩ h0 h1 h2
  · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [t333_0,Row.pose,Row.z,Row.q,Bary.lin]
  all_goals grind

theorem case243 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = -2)
    (h0 : (0:ℝ) < 2+b+c) (h1 : (0:ℝ) < 4) (h2 : (0:ℝ) < 3+a) :
    Cert ⟨false,a,2+b+c⟩ ⟨false,b,4⟩ ⟨true,c,3+a⟩ := by
  rw [abs_le] at ha hb hc
  apply realize t243_0_ok ⟨1+a,1+b,1+c⟩ h0 h1 h2
  · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [t243_0,Row.pose,Row.z,Row.q,Bary.lin]
  all_goals grind

theorem case423 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = -2)
    (h0 : (0:ℝ) < 4+b+c) (h1 : (0:ℝ) < 2) (h2 : (0:ℝ) < 3+a) :
    Cert ⟨false,a,4+b+c⟩ ⟨false,b,2⟩ ⟨true,c,3+a⟩ := by
  rw [abs_le] at ha hb hc
  apply realize t423_0_ok ⟨1+a,1+b,1+c⟩ h0 h1 h2
  · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [t423_0,Row.pose,Row.z,Row.q,Bary.lin]
  all_goals grind

theorem case113 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = 2)
    (h0 : (0:ℝ) < 1+b) (h1 : (0:ℝ) < 1+c) (h2 : (0:ℝ) < 3+a) :
    Cert ⟨false,a,1+b⟩ ⟨false,b,1+c⟩ ⟨false,c,3+a⟩ := by
  rw [abs_le] at ha hb hc
  apply realize t113_0_ok ⟨1-a,1-b,1-c⟩ h0 h1 h2
  · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [t113_0,Row.pose,Row.z,Row.q,Bary.lin]
  all_goals grind

theorem case221 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = 2)
    (h0 : (0:ℝ) < 2+b+c) (h1 : (0:ℝ) < 2) (h2 : (0:ℝ) < 1+a) :
    Cert ⟨false,a,2+b+c⟩ ⟨false,b,2⟩ ⟨true,c,1+a⟩ := by
  rw [abs_le] at ha hb hc
  apply realize t221_0_ok ⟨1-a,1-b,1-c⟩ h0 h1 h2
  · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
  all_goals norm_num [t221_0,Row.pose,Row.z,Row.q,Bary.lin]
  all_goals grind

theorem case133 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = 0) (sa : a < 0)
    (h0 : (0:ℝ) < 1+b) (h1 : (0:ℝ) < 3+c) (h2 : (0:ℝ) < 3+a) :
    Cert ⟨false,a,1+b⟩ ⟨false,b,3+c⟩ ⟨false,c,3+a⟩ := by
  rw [abs_le] at ha hb hc
  have cover : (0 ≤ -b ∧ 0 ≤ -a) ∨
      (0 ≤ c ∧ 0 ≤ b) ∨
      (0 ≤ -a ∧ 0 ≤ -c) := by grind
  rcases cover with branch|branch|branch
  · apply realize t133_0_ok ⟨1-c,-b,-a⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t133_0,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t133_1_ok ⟨1+a,c,b⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t133_1,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t133_2_ok ⟨1-b,-a,-c⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t133_2,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind

theorem case223 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = 0)
    (h0 : (0:ℝ) < 2+b+c) (h1 : (0:ℝ) < 2) (h2 : (0:ℝ) < 3+a) :
    Cert ⟨false,a,2+b+c⟩ ⟨false,b,2⟩ ⟨true,c,3+a⟩ := by
  rw [abs_le] at ha hb hc
  have cover : (0 ≤ -b ∧ 0 ≤ -a) ∨
      (0 ≤ c ∧ 0 ≤ b) ∨
      (0 ≤ -a ∧ 0 ≤ -c) ∨
      (0 ≤ b ∧ 0 ≤ a) ∨
      (0 ≤ -c ∧ 0 ≤ -b) ∨
      (0 ≤ a ∧ 0 ≤ c) := by grind
  rcases cover with branch|branch|branch|branch|branch|branch
  · apply realize t223_0_ok ⟨1-c,-b,-a⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t223_0,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t223_1_ok ⟨1+a,c,b⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t223_1,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t223_2_ok ⟨1-b,-a,-c⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t223_2,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t223_3_ok ⟨1+c,b,a⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t223_3,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t223_4_ok ⟨1-a,-c,-b⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t223_4,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t223_5_ok ⟨1+b,a,c⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t223_5,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind

theorem case241 (a b c : ℝ) (_ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = 0) (sb : 0 < b) (sc : c < 0)
    (h0 : (0:ℝ) < 2+b+c) (h1 : (0:ℝ) < 4) (h2 : (0:ℝ) < 1+a) :
    Cert ⟨false,a,2+b+c⟩ ⟨false,b,4⟩ ⟨true,c,1+a⟩ := by
  rw [abs_le] at _ha hb hc
  have cover : (0 ≤ -a ∧ 0 ≤ -c) ∨
      (0 ≤ b ∧ 0 ≤ a) := by grind
  rcases cover with branch|branch
  · apply realize t241_0_ok ⟨1-b,-a,-c⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t241_0,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t241_1_ok ⟨1+c,b,a⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t241_1,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind

theorem case421 (a b c : ℝ) (ha : |a| ≤ 1) (_hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : a+b+c = 0) (sa : 0 < a) (sc : c < 0)
    (h0 : (0:ℝ) < 4+b+c) (h1 : (0:ℝ) < 2) (h2 : (0:ℝ) < 1+a) :
    Cert ⟨false,a,4+b+c⟩ ⟨false,b,2⟩ ⟨true,c,1+a⟩ := by
  rw [abs_le] at ha _hb hc
  have cover : (0 ≤ b ∧ 0 ≤ a) ∨
      (0 ≤ -c ∧ 0 ≤ -b) := by grind
  rcases cover with branch|branch
  · apply realize t421_0_ok ⟨1+c,b,a⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t421_0,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind
  · apply realize t421_1_ok ⟨1-a,-c,-b⟩ h0 h1 h2
    · simp only [Bary.ok]; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    all_goals norm_num [t421_1,Row.pose,Row.z,Row.q,Bary.lin]
    all_goals grind

end
end Table
end Heptagon.ShortEdge
