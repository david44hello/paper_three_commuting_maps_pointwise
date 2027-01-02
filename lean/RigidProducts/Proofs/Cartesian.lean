-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section
open Filter MeasureTheory

namespace RigidProducts.System

def point : System where
  Ω := Unit
  μ := Measure.dirac ()
  T := MeasurableEquiv.refl _
  preserves := MeasurePreserving.id _

def overPoint (X : System) : Extension point where
  X := X
  base := {
    π := fun _ => ()
    law := ⟨measurable_const, by
      change X.μ.map (fun _ => ()) = Measure.dirac ()
      simp⟩
    intertwines := .rfl }
  law _ := X.μ
  measurable _ _ := measurable_const
  disintegration A D _ _ := by
    change Set Unit at D
    change X.μ (A ∩ (fun _ => ()) ⁻¹' D) =
      ∫⁻ _ in D, X.μ A ∂Measure.dirac ()
    by_cases h : () ∈ D
    · have hd : D = Set.univ := Set.eq_univ_of_forall fun _ => h
      simp [hd]
    · have hd : D = ∅ := Set.eq_empty_of_forall_notMem fun _ => h
      simp [hd]

def cartesian (X : System) : System where
  Ω := X.Ω × X.Ω
  μ := X.μ.prod X.μ
  T := X.T.prodCongr X.T
  preserves := X.preserves.prod X.preserves

def selfPair (X : System) : Pair X.overPoint X.overPoint where
  total := X.cartesian.overPoint
  left := ⟨Prod.fst, measurePreserving_fst, .rfl⟩
  right := ⟨Prod.snd, (show MeasurePreserving (@Prod.snd X.Ω X.Ω) (X.μ.prod X.μ) X.μ from measurePreserving_snd), .rfl⟩
  left_base := .rfl
  right_base := .rfl
  joint := Eventually.of_forall fun _ => Measure.map_id
  generates := ⟨id, measurable_id, Eventually.of_forall fun _ => rfl⟩

end RigidProducts.System
