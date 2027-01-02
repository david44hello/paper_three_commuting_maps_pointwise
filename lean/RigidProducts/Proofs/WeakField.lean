-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralSpectral

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace RigidProducts
namespace WeakField
variable {B : System} {X : Extension B}

abbrev Space (X : Extension B) (b : B.Ω) := Lp ℂ 2 (X.view.ν b)

/-- Weak measurability using the global sections of the extension as tests. -/
def Reads (X : Extension B) (u : ∀ b, Space X b) : Prop :=
  ∀ v : X.X.H, AEMeasurable (fun b => ⟪X.view.part b v, u b⟫_ℂ) B.μ

variable {u v : ∀ b, Space X b}

theorem part (X : Extension B) (f : X.X.H) : Reads X (fun b => X.view.part b f) :=
  fun g => (GeneralSpectral.view_inner_integral X.view (X := X) rfl g f).1.aemeasurable

theorem Reads.congr (h : Reads X u) (he : ∀ᵐ b ∂B.μ, u b = v b) : Reads X v := by
  intro f
  exact (h f).congr (he.mono (fun _ hh => congrArg _ hh))

theorem Reads.zero (X : Extension B) : Reads X (fun _ => 0) := by
  intro f
  simp only [inner_zero_right]
  exact aemeasurable_const

theorem Reads.add (h : Reads X u) (g : Reads X v) : Reads X (fun b => u b + v b) := by
  intro f
  simp only [inner_add_right]
  exact (h f).add (g f)

theorem Reads.sub (h : Reads X u) (g : Reads X v) : Reads X (fun b => u b - v b) := by
  intro f
  simp only [inner_sub_right]
  exact (h f).sub (g f)

theorem Reads.smul (h : Reads X u) {c : B.Ω → ℂ} (hc : AEMeasurable c B.μ) :
    Reads X (fun b => c b • u b) := by
  intro f
  simp only [inner_smul_right]
  exact hc.mul (h f)

theorem Reads.sum {ι : Type} {w : ι → ∀ b, Space X b} (t : Finset ι)
    (h : ∀ i, Reads X (w i)) : Reads X (fun b => ∑ i ∈ t, w i b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero X
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem dense_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) (v : ℕ → H) (hd : DenseRange v) :
    ‖x‖ = ⨆ n, ‖⟪v n, x⟫_ℂ‖ / ‖v n‖ := by
  let c (n : ℕ) := ‖⟪v n, x⟫_ℂ‖ / ‖v n‖
  have ub (n) : c n ≤ ‖x‖ := by
    by_cases hz : v n = 0
    · simp [c, hz]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
  have hb : BddAbove (Set.range c) := ⟨‖x‖, Set.forall_mem_range.mpr ub⟩
  have h (y : H) : ‖⟪y,x⟫_ℂ‖ ≤ (⨆ n, c n) * ‖y‖ := by
    refine hd.induction_on y (isClosed_le ((continuous_id.inner continuous_const).norm)
      (continuous_const.mul continuous_norm)) ?_
    intro n
    by_cases hz : v n = 0
    · simp [hz]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp (le_ciSup hb n)
  refine le_antisymm ?_ (ciSup_le ub)
  change ‖x‖ ≤ ⨆ n, c n
  by_cases hz : x = 0
  · rw [hz, norm_zero]
    exact le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _)) (le_ciSup hb 0)
  have hh := h x
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
    sq] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hz)

theorem Reads.norm (h : Reads X u) : AEMeasurable (fun b => ‖u b‖) B.μ := by
  obtain ⟨v, hd⟩ := X.view.dense_parts (X := X) rfl
  have hm (n : ℕ) : AEMeasurable (fun b => ‖X.view.part b (v n)‖) B.μ :=
    (Lp.stronglyMeasurable (X.view.size (v n))).measurable.norm.aemeasurable.congr
      ((X.view.part_size (v n)).mono fun _ hh => hh.symm)
  refine (AEMeasurable.iSup (fun n => (h (v n)).norm.div (hm n))).congr ?_
  filter_upwards [hd] with b hb
  exact (dense_norm _ _ hb).symm

end WeakField
end RigidProducts
