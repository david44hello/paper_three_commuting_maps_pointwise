-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

/-- Join the nonzero spectral slots with a frame spanning the projected dense family
in the kernel. Zero vectors in either family remain as padding. -/
theorem join_frame {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hp : PositiveCompact T) (e f : ℕ → H)
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    (ho' : Orthonormal ℂ (fun i : {i // f i ≠ 0} => f i))
    (he : ∀ j, T (e j) = (number T j : ℂ) • e j)
    (hz : ∀ j, number T j = 0 → e j = 0)
    (hc : ∀ x, (∀ j, ⟪e j, x⟫_ℂ = 0) → T x = 0)
    (P : H →L[ℂ] H) (hp1 : ∀ x, T (P x) = 0) (hp2 : ∀ x, T x = 0 → P x = x)
    (v : ℕ → H) (hv : DenseRange v)
    (hf : Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range (fun i => P (v i)))) :
    let E : Slot → H := fun i => if i.2 then e i.1 else f i.1
    (∀ i, T (E i) = (padded (number T) i : ℂ) • E i) ∧
      Orthonormal ℂ (fun i : {i // E i ≠ 0} => E i) ∧
      Dense (Submodule.span ℂ (Set.range E) : Set H) := by
  intro E
  have hker : Submodule.span ℂ (Set.range f) ≤ LinearMap.ker T.toLinearMap := by
    rw [hf]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hp1 (v i)
  have hTf (j : ℕ) : T (f j) = 0 :=
    hker (Submodule.subset_span (Set.mem_range_self j))
  have hcross (j k : ℕ) : ⟪e j, f k⟫_ℂ = 0 := by
    by_cases h : number T j = 0
    · rw [hz j h, inner_zero_left]
    have hs := hp.symmetric.apply_clm (e j) (f k)
    rw [he, hTf, inner_smul_left, Complex.conj_ofReal, inner_zero_right] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Complex.ofReal_ne_zero.mpr h)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, b⟩
    cases b
    · simp [E, padded, hTf]
    · exact he j
  · rintro ⟨⟨j, b⟩, hj⟩
    cases b
    · exact ho'.norm_eq_one ⟨j, hj⟩
    · exact ho.norm_eq_one ⟨j, hj⟩
  · rintro ⟨⟨j, b⟩, hj⟩ ⟨⟨k, c⟩, hk⟩ hne
    cases b <;> cases c
    · apply ho'.inner_eq_zero (i := ⟨j, hj⟩) (j := ⟨k, hk⟩)
      exact fun h => hne (Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl))
    · exact inner_eq_zero_symm.mp (hcross k j)
    · exact hcross j k
    · apply ho.inner_eq_zero (i := ⟨j, hj⟩) (j := ⟨k, hk⟩)
      exact fun h => hne (Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl))
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    have hTx : T x = 0 := hc x fun j => hx (e j) (Submodule.subset_span ⟨(j, true), rfl⟩)
    have hle : Submodule.span ℂ (Set.range (fun i => P (v i))) ≤
        Submodule.span ℂ (Set.range E) := by
      rw [← hf]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨(i, false), rfl⟩
    have horth (y : H) : ⟪P y, x⟫_ℂ = 0 := by
      refine hv.induction_on (p := fun z => ⟪P z, x⟫_ℂ = 0) y ?_ ?_
      · exact isClosed_eq (P.continuous.inner continuous_const) continuous_const
      · exact fun i => hx (P (v i)) (hle (Submodule.subset_span ⟨i, rfl⟩))
    simpa only [hp2 x hTx, inner_self_eq_zero] using horth x

end RigidProducts.GeneralSpectral
