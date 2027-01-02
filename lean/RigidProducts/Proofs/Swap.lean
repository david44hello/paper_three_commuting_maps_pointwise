-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.SectionViews
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Swap the coordinates on any realization of the relative square. -/
def Pair.flip (s : Pair X X) (z : s.total.X.Ω) : s.total.X.Ω :=
  s.generates.choose (s.right.π z, s.left.π z)

theorem Pair.flip_preserves (s : Pair X X) :
    MeasurePreserving s.flip s.total.X.μ s.total.X.μ := by
  let p := fun z => (s.left.π z, s.right.π z)
  have hp : Measurable p := s.left.law.measurable.prodMk s.right.law.measurable
  let r := s.generates.choose
  obtain ⟨hr, hrec⟩ := s.generates.choose_spec
  have hm : Measurable s.flip := hr.comp (measurable_swap.comp hp)
  refine ⟨hm, ?_⟩
  have hflip : ∀ᵐ b ∂B.μ, (s.total.law b).map s.flip = s.total.law b := by
    filter_upwards [s.joint, s.total.ae_law hrec] with b hj hb
    have hi : r ∘ p =ᵐ[s.total.law b] id := hb
    change (s.total.law b).map p = _ at hj
    change (s.total.law b).map (r ∘ Prod.swap ∘ p) = _
    rw [← Measure.map_map hr (measurable_swap.comp hp), ← Measure.map_map measurable_swap hp,
      hj, Measure.prod_swap, ← hj, Measure.map_map hr hp, Measure.map_congr hi, Measure.map_id]
  ext S hS
  rw [Measure.map_apply hm hS, ← s.total.bind_law,
    Measure.bind_apply (hm hS) s.total.measurable_law.aemeasurable,
    Measure.bind_apply hS s.total.measurable_law.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hflip] with b hb
  exact (Measure.map_apply hm hS).symm.trans (congrArg (fun μ => μ S) hb)

theorem Pair.flip_intertwines (s : Pair X X) :
    s.flip ∘ s.total.X.T =ᵐ[s.total.X.μ] s.total.X.T ∘ s.flip := by
  let p := fun z => (s.left.π z, s.right.π z)
  let r := s.generates.choose
  obtain ⟨hr, hrec⟩ := s.generates.choose_spec
  have hp : Measurable p := s.left.law.measurable.prodMk s.right.law.measurable
  have hrev : ∀ᵐ y ∂s.total.X.μ.map p, p (r y) = y := by
    apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (hp.comp hr) measurable_id)).mpr
    filter_upwards [hrec] with z hz
    exact congrArg p hz
  have hsw : (s.total.X.μ.map p).map Prod.swap = s.total.X.μ.map p := by
    ext S hS
    rw [Measure.map_apply measurable_swap hS, Measure.map_apply hp (measurable_swap hS),
      Measure.map_apply hp hS, ← s.total.bind_law,
      Measure.bind_apply (hp (measurable_swap hS)) s.total.measurable_law.aemeasurable,
      Measure.bind_apply (hp hS) s.total.measurable_law.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [s.joint] with b hb
    change (s.total.law b).map p = _ at hb
    rw [← Measure.map_apply hp (measurable_swap hS), ← Measure.map_apply measurable_swap hS,
      ← Measure.map_apply hp hS, hb, Measure.prod_swap]
  have hpflip : ∀ᵐ z ∂s.total.X.μ, p (s.flip z) = Prod.swap (p z) := by
    rw [← hsw] at hrev
    exact ae_of_ae_map hp.aemeasurable (ae_of_ae_map measurable_swap.aemeasurable hrev)
  have H := s.flip_preserves.quasiMeasurePreserving
  filter_upwards [s.left.intertwines, s.right.intertwines, hpflip,
    H.ae s.left.intertwines, H.ae s.right.intertwines,
    H.ae (s.total.X.preserves.quasiMeasurePreserving.ae hrec)] with z hl hr' hs hfl hfr hid
  change r (_, _) = s.total.X.T (s.flip z)
  refine Eq.trans (congrArg r ?_) hid
  have hx := congrArg Prod.fst hs
  have hy := congrArg Prod.snd hs
  exact Prod.ext (hr'.trans ((congrArg X.X.T hx.symm).trans hfl.symm))
    (hl.trans ((congrArg X.X.T hy.symm).trans hfr.symm))

variable {D : Kernels s}

theorem AdjointFormula.isometry (h : AdjointFormula D) : Isometry D.adj := by
  refine Isometry.of_dist_eq fun u v => ?_
  let g := (u - v : s.total.X.H)
  have hh : (D.adj u - D.adj v : s.total.X.H) =ᵐ[s.total.X.μ] star (g ∘ s.flip) := by
    filter_upwards [h u, h v, Lp.coeFn_sub (D.adj u) (D.adj v),
      s.flip_preserves.quasiMeasurePreserving.ae (Lp.coeFn_sub u v)] with x hu hv hd he
    change _ = star (g (s.flip x))
    rw [hd, Pi.sub_apply, hu, hv, he, Pi.sub_apply, star_sub]
    rfl
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hh, eLpNorm_star,
    eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable g).aestronglyMeasurable
      s.flip_preserves, ← Lp.norm_def]

theorem AdjointFormula.transport (h : AdjointFormula D) (k : s.total.X.H) :
    D.adj (s.total.X.U k) = s.total.X.U (D.adj k) := by
  apply Lp.ext
  filter_upwards [h (s.total.X.U k), s.flip_intertwines,
    s.flip_preserves.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving k s.total.X.preserves),
    Lp.coeFn_compMeasurePreserving (D.adj k) s.total.X.preserves,
    s.total.X.preserves.quasiMeasurePreserving.ae (h k)] with z hz he h1 h2 h3
  change s.flip (s.total.X.T z) = s.total.X.T (s.flip z) at he
  change D.adj (s.total.X.U k) z = star ((s.total.X.U k) (s.flip z)) at hz
  change D.adj k _ = star (k (s.flip (s.total.X.T z))) at h3
  exact hz.trans ((congrArg star h1).trans ((congrArg (fun w => star (k w)) he.symm).trans
    (h3.symm.trans h2.symm)))

end RigidProducts
