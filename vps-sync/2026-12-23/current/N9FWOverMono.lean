import Q484.Refs25.TorsionBase
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9_fw_over_mono (W : Set (fwBase A s k)) (a : ℕ)
    (hw : IsClosed W) (hi : IsIrreducible W) (hd : topologicalKrullDim W = a)
    (support : ∀ (V : Set (fwBase A s k)) (b : ℕ) (hv : IsClosed V),
      IsIrreducible V → topologicalKrullDim V = b →
      let I := vanishingIdeal (X := fwBase A s k) ⟨V,hv⟩
      AlgebraicGeometry.IsReduced I.subscheme ∧ IrreducibleSpace I.subscheme ∧
      topologicalKrullDim I.subscheme = b ∧ Set.range I.subschemeι = V ∧
      ∀ f : Spec (.of L) ⟶ fwBase A s k, f (⊥ : PrimeSpectrum L) ∈ V ↔
        ∃! g : Spec (.of L) ⟶ I.subscheme, g ≫ I.subschemeι = f) :
    let B := Over.mk (pullback.snd (incidencePower (Fin k) A.variety).hom s)
    let I := vanishingIdeal (X := fwBase A s k) ⟨W,hw⟩
    let Z := Over.mk (I.subschemeι ≫ B.hom)
    let j : Z ⟶ B := Over.homMk I.subschemeι rfl
    Mono j ∧ IsClosedImmersion j.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      IrreducibleSpace Z.left ∧ topologicalKrullDim Z.left = a ∧ Set.range j.left = W ∧
      ∀ x : fieldSource L ⟶ B, x.left (⊥ : PrimeSpectrum L) ∈ W ↔
        ∃! z : fieldSource L ⟶ Z, z ≫ j = x := by
  intro B I Z j
  obtain ⟨hr,hi',hd',he,hf⟩ := support W a hw hi hd
  have hj : Mono j := by
    constructor
    intro T u v huv
    apply Over.OverMorphism.ext
    apply (cancel_mono I.subschemeι).mp
    exact congrArg (fun t : T ⟶ B => t.left) huv
  refine ⟨hj, show IsClosedImmersion I.subschemeι from inferInstance,hr,hi',hd',he,?_⟩
  intro x
  refine (hf x.left).trans ?_
  constructor
  · rintro ⟨g,hg,_⟩
    have hg' : g ≫ Z.hom = (fieldSource L).hom := by
      change g ≫ I.subschemeι ≫ B.hom = _
      exact (Category.assoc g I.subschemeι B.hom).symm.trans
        ((congrArg (fun t : Spec (.of L) ⟶ fwBase A s k => t ≫ B.hom) hg).trans (Over.w x))
    let z : fieldSource L ⟶ Z := Over.homMk g hg'
    have hz : z ≫ j = x := Over.OverMorphism.ext hg
    exact ⟨z,hz,fun y hy => (cancel_mono j).mp (hy.trans hz.symm)⟩
  · rintro ⟨z,hz,_⟩
    have h : z.left ≫ I.subschemeι = x.left :=
      congrArg (fun t : fieldSource L ⟶ B => t.left) hz
    exact ⟨z.left,h,fun y hy => (cancel_mono I.subschemeι).mp (hy.trans h.symm)⟩
#print axioms n9_fw_over_mono
end Q484.Local
