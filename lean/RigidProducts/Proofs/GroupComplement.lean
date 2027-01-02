-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.TensorDetect
public import RigidProducts.Proofs.Complement

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RigidProducts.Product

variable {B : System} {ι : Type} [Fintype ι] {X : ι → Extension B} (p : Product X) (i : ι)

/-- Keep the base with the remaining coordinates and push the conditional
laws through the same factor as the global law. -/
def complementExtension : Extension B where
  X := p.complementWithBase i
  base := p.complementBase i
  law b := (p.total.law b).map (p.complementWithBaseFactor i).π
  prob b := by infer_instance
  measurable A hA := by
    have hf := (p.complementWithBaseFactor i).law.measurable
    simp_rw [Measure.map_apply hf hA]
    exact p.total.measurable _ (hA.preimage hf)
  disintegration A D hA hD := by
    have hf := (p.complementWithBaseFactor i).law.measurable
    have hb := (p.complementBase i).law.measurable
    rw [← (p.complementWithBaseFactor i).law.map_eq, Measure.map_apply hf (hA.inter (hD.preimage hb)),
      Set.preimage_inter, Set.preimage_preimage]
    simp_rw [Measure.map_apply hf hA]
    exact p.total.disintegration _ _ (hA.preimage hf) hD

omit [Fintype ι] in
private theorem ae_marginals :
    ∀ᵐ b ∂B.μ, ∀ j, MeasurePreserving (p.coord j).π (p.total.law b) ((X j).law b) := by
  filter_upwards [p.joint] with b hb
  have hm : MeasurePreserving (fun z j => (p.coord j).π z) (p.total.law b)
      (Measure.infinitePi fun j => (X j).law b) :=
    ⟨measurable_pi_iff.mpr fun j => (p.coord j).law.measurable, hb⟩
  exact fun j => (measurePreserving_eval_infinitePi (fun k => (X k).law b) j).comp hm

/-- Regroup the product as one coordinate and all the others over the base.
The total extension and both projections are unchanged. -/
def asPair : Pair (X i) (p.complementExtension i) where
  total := p.total
  left := p.coord i
  right := p.complementWithBaseFactor i
  left_base := p.common i
  right_base := .rfl
  joint := by
    filter_upwards [p.indepFun_complementWithBase i, p.ae_marginals] with b hi hm
    have he := hi.map_prod_eq_prod_map_map (hm i).measurable.aemeasurable
      (p.complementWithBaseFactor i).law.measurable.aemeasurable
    rw [(hm i).map_eq] at he
    exact he
  generates := p.complement_generates i

omit [Fintype ι] in
/-- Independence factors the L² norm of any finite subproduct, including the empty one. -/
private theorem independent_prod_norm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : ι → Ω → ℂ} (hu : ∀ j, Measurable (u j))
    (hi : iIndepFun u μ) (s : Finset ι) :
    eLpNorm (fun z => ∏ j ∈ s, u j z) 2 μ = ∏ j ∈ s, eLpNorm (u j) 2 μ := by
  induction s using Finset.cons_induction with
  | empty => simp [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
  | cons j s hj ih =>
    have hind : IndepFun (u j) (fun z => ∏ k ∈ s, u k z) μ := by
      simp only [← Finset.prod_apply]
      exact (hi.indepFun_finsetProd_of_notMem hu hj).symm
    simp only [Finset.prod_cons]
    rw [Flattening.independent_product_norm (hu j)
      (s.measurable_prod fun k _ => hu k) hind, ih]

/-- Integrate a uniform bound on the conditional L² norms over the probability base. -/
private theorem memLp_of_conditional_bound {Z : Extension B} {u : Z.X.Ω → ℂ}
    (hu : Measurable u) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hb : ∀ᵐ b ∂B.μ, eLpNorm u 2 (Z.law b) ≤ c) : MemLp u 2 Z.X.μ := by
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable).mpr
  rw [← Z.lintegral_law (hu.eNorm.pow_const _)]
  refine lt_of_le_of_lt (b := ∫⁻ _b, c ^ (2 : ℝ≥0∞).toReal ∂B.μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hb] with b h
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos two_ne_zero ENNReal.ofNat_ne_top),
      ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hu.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow h ENNReal.toReal_nonneg
  · rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc

/-- Bounded conditional norms suffice for the product over any subset of coordinates. -/
private theorem memLp_subproduct (C : ∀ j, Coordinate (X j)) (f : ∀ j, (X j).X.H)
    (hf : ∀ j, BoundedField (C j).D.sec (f j)) (s : Finset ι) :
    MemLp (fun z => ∏ j ∈ s, f j ((p.coord j).π z)) 2 p.total.X.μ := by
  choose c hc using hf
  have hbound (j : ι) : ∀ᵐ b ∂B.μ, eLpNorm (f j) 2 ((X j).law b) ≤ ENNReal.ofReal (c j) := by
    rw [← (C j).D.sec_law]
    filter_upwards [hc j, (C j).D.sec.represent (f j)] with b hb hr
    rw [← eLpNorm_congr_ae hr, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hb
  let u (j : ι) := f j ∘ (p.coord j).π
  have hm (j : ι) : Measurable (u j) :=
    (Lp.stronglyMeasurable (f j)).measurable.comp (p.coord j).law.measurable
  refine memLp_of_conditional_bound (Z := p.total) (s.measurable_fun_prod fun j _ => hm j)
    (c := ∏ j ∈ s, ENNReal.ofReal (c j)) (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) ?_
  filter_upwards [p.ae_iIndepFun, p.ae_marginals, ae_all_iff.mpr hbound] with b hi hp hb
  have hind : iIndepFun u (p.total.law b) :=
    hi.comp (fun j => ⇑(f j)) fun j => (Lp.stronglyMeasurable (f j)).measurable
  refine (independent_prod_norm hm hind s).trans_le (Finset.prod_le_prod ?_)
  intro j _
  exact (eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable (f j)).aestronglyMeasurable
    (hp j)).trans_le (hb j)

/-- The complementary tensor ignores the base entry. Its pullback recovers
the subproduct, which proves square integrability for the pushforward law. -/
private theorem exists_complement_tensor [DecidableEq ι] (C : ∀ j, Coordinate (X j))
    (f : ∀ j, (X j).X.H) (hf : ∀ j, BoundedField (C j).D.sec (f j)) :
    ∃ g : (p.complementWithBase i).H, ∀ᵐ z ∂p.total.X.μ,
      g ((p.complementWithBaseFactor i).π z) = ∏ j ∈ Finset.univ.erase i, f j ((p.coord j).π z) := by
  let G : (p.complementWithBase i).Ω → ℂ :=
    fun y => ∏ j : {j // j ≠ i}, f j.val (y.2 j)
  have hm : Measurable G := Finset.measurable_fun_prod _ fun j _ =>
    (Lp.stronglyMeasurable (f j.val)).measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have he : (fun z => ∏ j ∈ Finset.univ.erase i, f j ((p.coord j).π z)) =
      G ∘ (p.complementWithBaseFactor i).π := by
    funext z
    exact Finset.prod_subtype (p := fun j => j ≠ i) _ (by simp) (fun j => f j ((p.coord j).π z))
  have hG : MemLp G 2 (p.complementWithBase i).μ := by
    rw [← (p.complementWithBaseFactor i).law.map_eq,
      memLp_map_measure_iff hm.aestronglyMeasurable (p.complementWithBaseFactor i).law.aemeasurable,
      ← he]
    exact p.memLp_subproduct C f hf _
  refine ⟨hG.toLp G, ?_⟩
  filter_upwards [(p.complementWithBaseFactor i).law.quasiMeasurePreserving.ae hG.coeFn_toLp]
    with z hz
  exact hz.trans (congrFun he z).symm

/-- Apply the pair action to one factor and the product of all remaining factors. -/
theorem elementaryAction (C : ∀ i, Coordinate (X i))
    (axis : ∀ i, Axis (C i) p.total.view)
    (h : ∀ i, PairAction (p.asPair i) (C i) p.total.view (axis i)) :
    ElementaryAction p C p.total.view axis := by
  constructor
  intro _ i P d hP f hf v hv
  obtain ⟨g, hg⟩ := p.exists_complement_tensor i C f hf
  have hvg : ∀ᵐ z ∂p.total.X.μ, v z =
      f i ((p.coord i).π z) * g ((p.complementWithBaseFactor i).π z) := by
    filter_upwards [hv, hg] with z hz he
    rw [hz, he, Finset.mul_prod_erase _ (fun j => f j ((p.coord j).π z)) (Finset.mem_univ i)]
  have ha := (h i).on_pure P d hP (f i) (hf i) g v hvg
  filter_upwards [ha, hg] with z hz he
  change (axis i).act P v z = (C i).D.op P (f i) ((p.coord i).π z) *
    g ((p.complementWithBaseFactor i).π z) at hz
  rw [hz, he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end RigidProducts.Product
