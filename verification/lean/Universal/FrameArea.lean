module

public import Universal.Translate
public import Packing.Cell

@[expose] public section

namespace Pessimal
noncomputable section

variable {z w : ℂ}

theorem area_frame (h : det z w ≠ 0) (K : Set ℂ) :
    area (frame z w h '' K) = |det z w| * area K := by
  have he : area (frame z w h '' K) =
      |det (frame z w h 1) (frame z w h Complex.I)| * area K :=
    area_linear_image (frame z w h).toLinearEquiv K
  simpa only [frame_one, frame_I] using he

theorem area_frame_symm (h : det z w ≠ 0) (K : Set ℂ) :
    area ((frame z w h).symm '' K) = area K / |det z w| := by
  apply (eq_div_iff (abs_ne_zero.mpr h)).mpr
  rw [mul_comm, ← area_frame h, Set.image_image]
  simp

end
end Pessimal
