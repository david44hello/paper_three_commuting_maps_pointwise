-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.LinearOp
public import RigidProducts.Proofs.ProductDensity

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {ι : Type} [Fintype ι] {X : ι → Extension B}

variable {p : Product X} {C : ∀ i, Coordinate (X i)} {V : View B p.total.X}
    {axis : ∀ i, Axis (C i) V}

/-- A bounded operator field sends a bounded section to a bounded section. -/
theorem Coordinate.op_bounded {Y : Extension B} (F : Coordinate Y) (P : F.K)
    (hp : BoundedField F.D.hs P) (f : Y.X.H) (hf : BoundedField F.D.sec f) :
    BoundedField F.D.sec (F.D.op P f) := by
  have hz : BoundedField F.D.hs 0 := by
    refine ⟨0, ?_⟩
    filter_upwards [F.D.hs.part_smul 0 0] with b hb
    simp only [zero_smul] at hb
    simp [hb]
  have hzero : F.D.op 0 f = 0 := by
    have he := F.ops.formula.smul 0 _ hz
    rw [zero_smul] at he
    rw [he]
    exact zero_smul ℂ (F.D.op 0 f)
  obtain ⟨G, hnorm, _, hact⟩ := F.ops.singular.realise
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hf
  refine ⟨c * d, ?_⟩
  filter_upwards [hnorm P 0, hact P ⟨_, hc⟩ f, hact 0 hz f,
    F.D.sec.part_smul 0 f, hc, hd] with b hn ha hb hz' h₁ h₂
  rw [hzero] at hb
  simp only [zero_smul] at hz'
  rw [hz'] at hb
  rw [sub_zero] at hn
  have he : F.D.sec.part b (F.D.op P f) = (G b P - G b 0) (F.D.sec.part b f) := by
    change _ = G b P _ - G b 0 _
    rw [ha, ← hb, sub_zero]
  rw [he]
  exact ((G b P - G b 0).le_of_opNorm_le (hn.trans h₁) _).trans
    (mul_le_mul_of_nonneg_left h₂ ((norm_nonneg _).trans h₁))

/-- A fold without repetitions replaces exactly the coordinates in the list. -/
private theorem ElementaryAction.folded_on_pure [DecidableEq ι]
    (h : ElementaryAction p C V axis)
    (P : ∀ i, (C i).K) (d : ι → ℕ) (hp : ∀ i, (C i).D.Proj (P i) (d i))
    (l : List ι) (hn : l.Nodup)
    (f : ∀ i, (X i).X.H) (hf : ∀ i, BoundedField (C i).D.sec (f i))
    (v : p.total.X.H) (hv : ∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x)) :
    ∀ᵐ x ∂p.total.X.μ, folded (fun i => (axis i).act (P i)) l v x =
      ∏ i, (if i ∈ l then (C i).D.op (P i) (f i) else f i) ((p.coord i).π x) := by
  induction l with
  | nil => simpa [folded] using hv
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
    let g (j : ι) := if j ∈ l then (C j).D.op (P j) (f j) else f j
    have hg (j : ι) : BoundedField (C j).D.sec (g j) := by
      unfold g
      split
      · exact (C j).op_bounded (P j) (hp j).1 (f j) (hf j)
      · exact hf j
    have step := h.on_pure i (P i) (d i) (hp i) g hg
      (folded (fun j => (axis j).act (P j)) l v) (ih hl)
    have he : Function.update g i ((C i).D.op (P i) (g i)) =
        fun j => if j ∈ i :: l then (C j).D.op (P j) (f j) else f j := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [g, hi]
      · simp [g, hji]
    rw [he] at step
    exact step

/-- Applying each projection once acts on every coordinate of a pure tensor. -/
theorem ElementaryAction.action (h : ElementaryAction p C V axis) : TensorAction p C V axis := by
  classical
  constructor
  intro P d hp l hn hl f hf v hv
  simpa only [ite_eq_left (hl _)] using h.folded_on_pure P d hp l hn f hf v hv

/-- Different axes replace disjoint coordinates on bounded elementary tensors.
Their two compositions agree everywhere by linearity and continuity. -/
theorem ElementaryAction.commute (h : ElementaryAction p C V axis)
    (P : ∀ i, (C i).K) (d : ι → ℕ) (hp : ∀ i, (C i).D.Proj (P i) (d i))
    (i j : ι) (v : p.total.X.H) :
    (axis i).act (P i) ((axis j).act (P j) v) =
      (axis j).act (P j) ((axis i).act (P i) v) := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  let A := ((axis i).act (P i)).comp ((axis j).act (P j))
  let D := ((axis j).act (P j)).comp ((axis i).act (P i))
  have hd := p.dense_bounded_tensors (fun k => (C k).D.sec) (fun k => (C k).D.sec_law)
  refine closure_minimal ?_ (isClosed_eq A.continuous D.continuous) (hd v)
  change Submodule.span ℂ _ ≤ A.toLinearMap.eqLocus D.toLinearMap
  refine Submodule.span_le.mpr ?_
  rintro w ⟨f, hf, hw⟩
  change A w = D w
  apply Lp.ext
  have h₁ := h.folded_on_pure P d hp [i, j] (by simp [hij]) f hf w hw
  have h₂ := h.folded_on_pure P d hp [j, i] (by simp [Ne.symm hij]) f hf w hw
  have hmem (k : ι) : k ∈ [i, j] ↔ k ∈ [j, i] := by simp [or_comm]
  filter_upwards [h₁, h₂] with x hx hy
  simp_rw [hmem] at hx
  exact hx.trans hy.symm

end RigidProducts
