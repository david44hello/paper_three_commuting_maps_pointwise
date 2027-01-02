-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

namespace RigidProducts

variable {ι : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (P Q : ι → E →L[ℂ] E)

@[simp] theorem folded_nil_apply (v : E) : folded P [] v = v := rfl

@[simp] theorem folded_cons_apply (i : ι) (l : List ι) (v : E) :
    folded P (i :: l) v = P i (folded P l v) := rfl

theorem norm_folded_apply_le (hP : ∀ i (v : E), ‖P i v‖ ≤ ‖v‖)
    (l : List ι) (v : E) : ‖folded P l v‖ ≤ ‖v‖ := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact (hP i (folded P l v)).trans ih

theorem folded_comm (hcomm : ∀ i j (v : E), P i (P j v) = P j (P i v))
    (i : ι) (l : List ι) (v : E) : P i (folded P l v) = folded P l (P i v) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [folded_cons_apply, hcomm, ih, folded_cons_apply]

section Projections

variable (hP : ∀ i (v : E), ‖v‖ ^ 2 = ‖P i v‖ ^ 2 + ‖v - P i v‖ ^ 2)
  (hcomm : ∀ i j (v : E), P i (P j v) = P j (P i v))

include hP

theorem norm_apply_le_of_pythagoras (i : ι) (v : E) : ‖P i v‖ ≤ ‖v‖ := by
  nlinarith only [hP i v, sq_nonneg ‖v - P i v‖, norm_nonneg v]

include hcomm

/-- Commutation lets us estimate each additional drop using the original vector. -/
theorem norm_sq_sub_norm_folded_sq_le (l : List ι) (v : E) :
    ‖v‖ ^ 2 - ‖folded P l v‖ ^ 2 ≤ (l.map fun i => ‖v - P i v‖ ^ 2).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [folded_cons_apply, List.map_cons, List.sum_cons]
    have h := norm_folded_apply_le P (norm_apply_le_of_pythagoras P hP) l (v - P i v)
    rw [map_sub, ← folded_comm P hcomm] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith only [hP i (folded P l v), hs, ih]

-- Idempotence is needed to turn the norm drop into the squared residual.
variable (hidem : ∀ i (v : E), P i (P i v) = P i v)
include hidem

theorem norm_sq_eq_folded (l : List ι) (v : E) :
    ‖v‖ ^ 2 = ‖folded P l v‖ ^ 2 + ‖v - folded P l v‖ ^ 2 := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    rw [folded_cons_apply, folded_comm P hcomm]
    have hfix : P i (folded P l (P i v)) = folded P l (P i v) := by
      rw [folded_comm P hcomm, hidem]
    have hs := hP i (v - folded P l (P i v))
    rw [map_sub, hfix, sub_sub_sub_cancel_right] at hs
    linarith only [hP i v, ih (P i v), hs]

/-- The squared loss of commuting projections is bounded by the sum of the
individual squared losses, all evaluated on the same vector. -/
theorem norm_sub_folded_sq_le (l : List ι) (v : E) :
    ‖v - folded P l v‖ ^ 2 ≤ (l.map fun i => ‖v - P i v‖ ^ 2).sum := by
  linarith only [norm_sq_eq_folded P hP hcomm hidem l v,
    norm_sq_sub_norm_folded_sq_le P hP hcomm l v]

end Projections

section Telescope

variable (hP : ∀ i (v : E), ‖P i v‖ ≤ ‖v‖) (hQ : ∀ i (v : E), ‖Q i v‖ ≤ ‖v‖)
include hP hQ

/-- Telescope two lists of contractions acting on possibly different vectors. -/
theorem norm_folded_apply_sub_le (l : List ι) (v w : E) :
    ‖folded P l v - folded Q l w‖ ≤
      ‖v - w‖ + (l.map fun i => ‖P i - Q i‖ * ‖w‖).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [folded_cons_apply, folded_cons_apply, List.map_cons, List.sum_cons]
    calc
      _ ≤ ‖P i (folded P l v) - P i (folded Q l w)‖ +
          ‖P i (folded Q l w) - Q i (folded Q l w)‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (P i (folded P l v)) (P i (folded Q l w)) (Q i (folded Q l w))
      _ ≤ ‖folded P l v - folded Q l w‖ + ‖P i - Q i‖ * ‖w‖ := by
        refine add_le_add ?_ ?_
        · rw [← map_sub]
          exact hP i _
        · exact ((P i - Q i).le_opNorm (folded Q l w)).trans
            (mul_le_mul_of_nonneg_left (norm_folded_apply_le Q hQ l w) (norm_nonneg _))
      _ ≤ _ := by linarith only [ih]

/-- The operator norm telescope needs no commutation assumptions. -/
theorem norm_folded_sub_le (l : List ι) :
    ‖folded P l - folded Q l‖ ≤ (l.map fun i => ‖P i - Q i‖).sum := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · exact List.sum_nonneg fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _
  · intro v
    have hsum : (l.map fun i => ‖P i - Q i‖ * ‖v‖).sum =
        (l.map fun i => ‖P i - Q i‖).sum * ‖v‖ := by
      induction l with
      | nil => simp
      | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
    change ‖folded P l v - folded Q l v‖ ≤ _
    simpa only [sub_self, norm_zero, zero_add, hsum] using
      norm_folded_apply_sub_le P Q hP hQ l v v

end Telescope

end RigidProducts
