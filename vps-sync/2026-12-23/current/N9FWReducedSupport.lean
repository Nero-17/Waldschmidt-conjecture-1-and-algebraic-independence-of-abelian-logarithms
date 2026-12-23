import Q484.Refs25.TorsionBase
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem n9_reduced_closed {X : Scheme.{0}} (W : Set X) (hw : IsClosed W) :
    AlgebraicGeometry.IsReduced (vanishingIdeal (X := X) ⟨W,hw⟩).subscheme := by
  let I := vanishingIdeal (X := X) ⟨W,hw⟩
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover I.subscheme
    I.subschemeCover.openCover).mpr
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U.1) ⧸ I.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem n9_field_factor {X Y : Scheme.{0}} {L : Type} [Field L]
    (i : Y ⟶ X) [IsClosedImmersion i] (f : Spec (.of L) ⟶ X) :
    f (⊥ : PrimeSpectrum L) ∈ Set.range i ↔
      ∃! g : Spec (.of L) ⟶ Y, g ≫ i = f := by
  constructor
  · rintro ⟨y,hy⟩
    haveI : Surjective (pullback.snd i f) := by
      constructor
      intro t
      have ht : t = (⊥ : PrimeSpectrum L) := Subsingleton.elim _ _
      subst t
      obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := i) (g := f) y (⊥ : PrimeSpectrum L) hy
      exact ⟨z,hz⟩
    haveI := isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
    have fac : (inv (pullback.snd i f) ≫ pullback.fst i f) ≫ i = f := by
      rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]
    exact ⟨_,fac,fun g hg => (cancel_mono i).mp (hg.trans fac.symm)⟩
  · rintro ⟨g,hg,_⟩
    rw [← hg]
    exact ⟨g (⊥ : PrimeSpectrum L),rfl⟩

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_fw_reduced_support (W : Set (fwBase A s k)) (a : ℕ)
    (hw : IsClosed W) (hi : IsIrreducible W) (hd : topologicalKrullDim W = a) :
    let I := vanishingIdeal (X := fwBase A s k) ⟨W,hw⟩
    AlgebraicGeometry.IsReduced I.subscheme ∧ IrreducibleSpace I.subscheme ∧
      topologicalKrullDim I.subscheme = a ∧ Set.range I.subschemeι = W ∧
      ∀ f : Spec (.of L) ⟶ fwBase A s k, f (⊥ : PrimeSpectrum L) ∈ W ↔
        ∃! g : Spec (.of L) ⟶ I.subscheme, g ≫ I.subschemeι = f := by
  intro I
  have hr : Set.range I.subschemeι = W := I.range_subschemeι
  refine ⟨n9_reduced_closed W hw,Subtype.irreducibleSpace hi,hd,hr,?_⟩
  intro f
  have e := n9_field_factor I.subschemeι f
  rw [hr] at e
  exact e

theorem n9_fw_eval_factor (Z : Set (incidencePower (Fin k) A.variety).left)
    (hz : IsClosed Z) (u : Fin k → (Over.mk s ⟶ A.variety)) :
    let I := vanishingIdeal (X := fwBase A s k)
      ⟨fwClosed A s k Z,fwClosed_isClosed A s k Z hz⟩
    (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z ↔
      ∃! g : Spec (.of L) ⟶ I.subscheme,
        g ≫ I.subschemeι = (fwPointEquiv A s k (Pi.lift u)).left := by
  intro I
  have hr : Set.range I.subschemeι = fwClosed A s k Z := I.range_subschemeι
  have e := n9_field_factor I.subschemeι (fwPointEquiv A s k (Pi.lift u)).left
  rw [hr] at e
  exact (fwEval_mem A s k Z u).symm.trans e
end Q484.Local
