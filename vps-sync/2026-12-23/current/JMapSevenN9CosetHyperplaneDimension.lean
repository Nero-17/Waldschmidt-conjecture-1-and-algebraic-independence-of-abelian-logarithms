import JMapSevenN9PositiveDimensionalAvoidance
import JMapSevenN9HyperplaneThroughImage
import JMapSevenN9PositiveComponentDrop
import Q484.Local.SmoothDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart TopologicalSpace Topology
open scoped CategoryTheory.MonObj Classical ENat
namespace Q484.Local
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {L I : Type} [Field L] [Finite I]

private theorem n9CutPositiveComponents [Infinite L] {X : Type} [TopologicalSpace X]
    [NoetherianSpace X] (D : ℕ) (dim : topologicalKrullDim X ≤ D)
    (W : Set X) (hw : IsClosed W) (pos : 0 < topologicalKrullDim W)
    (F : X → space I L) (cont : Continuous F)
    (y : Spec (.of L) ⟶ space I L) (hy : y ≫ projection I L = 𝟙 _)
    (avoid : ∀ Z : Set X, IsClosed Z → 0 < topologicalKrullDim Z →
      ∃ x : Spec (.of L) ⟶ space I L, x ≫ projection I L = 𝟙 _ ∧ x ≠ y ∧
        ∃ a ∈ Z, F a = x (⊥ : PrimeSpectrum L)) :
    ∃ f : grading I L 1, f.val ≠ 0 ∧
      y (⊥ : PrimeSpectrum L) ∉ Proj.basicOpen (grading I L) f.val ∧
      let C := F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
      IsClosed (W ∩ C) ∧ topologicalKrullDim (W ∩ C : Set X) < topologicalKrullDim W := by
  let R := {T : Set W | T ∈ irreducibleComponents W ∧ 0 < topologicalKrullDim T}
  have fin : R.Finite := NoetherianSpace.finite_irreducibleComponents.subset
    (fun _ h => h.1)
  letI : Finite ↥R := fin.to_subtype
  obtain ⟨T,hT,hpos⟩ := (n9PositiveComponentDrop D dim W ∅ hw isClosed_empty pos).1
  letI : Nonempty ↥R := ⟨⟨T,hT,hpos⟩⟩
  have pick (r : ↥R) : ∃ x : Spec (.of L) ⟶ space I L,
      x ≫ projection I L = 𝟙 _ ∧ x ≠ y ∧
        ∃ a ∈ (Subtype.val : W → X) '' r.val, F a = x (⊥ : PrimeSpectrum L) := by
    apply avoid
    · exact hw.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ r.property.1)
    · exact r.property.2.trans_le
        (IsEmbedding.subtypeVal.homeomorphImage r.val).isInducing.topologicalKrullDim_le
  choose x hx using pick
  obtain ⟨f,ne,miss,hit⟩ := n9HyperplaneThroughImage y x hy
    (fun r => (hx r).1) (fun r => (hx r).2.1)
  refine ⟨f,ne,miss,?_⟩
  intro C
  have hc : IsClosed C :=
    (Proj.basicOpen (grading I L) f.val).isOpen.isClosed_compl.preimage cont
  refine ⟨hw.inter hc,(n9PositiveComponentDrop D dim W C hw hc pos).2 ?_⟩
  intro Z hz hp sub
  let r : ↥R := ⟨Z,hz,hp⟩
  obtain ⟨a,⟨w,hw',eq⟩,ha⟩ := (hx r).2.2
  have no : F w.val ∉ Proj.basicOpen (grading I L) f.val := sub hw'
  rw [eq,ha] at no
  exact no (hit r)

variable {K : Type} [Field K] [NumberField K] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)

theorem n9CosetHyperplaneDimension (N : ℕ) (hN : 0 < N)
    (milne : IsFinite ((n9FWActualAbelian A s k).multiplication N).left)
    (b : Fin k → (Over.mk s ⟶ A.variety))
    (W : Set (fwBase A s k)) (hw : IsClosed W) (pos : 0 < topologicalKrullDim W)
    (e : (n9FWActualAbelian A s k).variety.left ⟶ space I L) [IsClosedImmersion e]
    (he : e ≫ projection I L = (n9FWActualAbelian A s k).variety.hom) :
    let B := n9FWActualAbelian A s k
    let F := (B.multiplication N).left ≫ e
    let y := (fwPointEquiv A s k (Pi.lift b)).left ≫ F
    ∃ f : grading I L 1, f.val ≠ 0 ∧
      y (⊥ : PrimeSpectrum L) ∉ Proj.basicOpen (grading I L) f.val ∧
      let W' := W ∩ F ⁻¹' (↑(Proj.basicOpen (grading I L) f.val) : Set (space I L))ᶜ
      IsClosed W' ∧ topologicalKrullDim W' < topologicalKrullDim W ∧
      ∀ u : Fin k → (Over.mk s ⟶ A.variety), (∀ i, (u i)^N = (b i)^N) →
        (fwEval A s k u ∈ W' ↔ fwEval A s k u ∈ W) := by
  intro B F y
  letI : GrpObj (fwRepresentedBase A s k) := fwRepresentedGroup A s k
  letI : IsCommMonObj (fwRepresentedBase A s k) := fwRepresentedComm A s k
  let P := fun u : Fin k → (Over.mk s ⟶ A.variety) =>
    (fwPointEquiv A s k (Pi.lift u) : fieldSource L ⟶ B.variety)
  let x := fun u => (P u).left ≫ F
  have pointOverBase (u) : x u ≫ projection I L = 𝟙 _ := by
    unfold x F
    rw [Category.assoc,Category.assoc,he]
    have hm : (B.multiplication N).left ≫ B.variety.hom = B.variety.hom :=
      Over.w (B.multiplication N)
    rw [hm]
    exact Over.w (P u)
  have mult (u) : P u ≫ B.multiplication N =
      fwPointEquiv A s k (fwProductPow A s k N (Pi.lift u)) := by
    have h := B.multiplication_apply (N : ℤ) (T := fieldSource L) (Additive.ofMul (P u))
    rw [natCast_zsmul] at h
    exact h.trans ((fwPowerActual A s k).2.2.2.2 N (Pi.lift u))
  have same (u) : x u = y ↔ ∀ i, (u i)^N = (b i)^N := by
    rw [← fwProductPow_iff A s k N u b]
    constructor
    · intro eq
      have eq' : P u ≫ B.multiplication N = P b ≫ B.multiplication N := by
        apply Over.OverMorphism.ext
        apply (cancel_mono e).mp
        change ((P u).left ≫ (B.multiplication N).left) ≫ e =
          ((P b).left ≫ (B.multiplication N).left) ≫ e
        rw [Category.assoc,Category.assoc]
        exact eq
      rw [mult,mult] at eq'
      exact (fwPointEquiv A s k).injective eq'
    · intro eq
      have eq' := (mult u).trans ((congrArg (fwPointEquiv A s k) eq).trans (mult b).symm)
      have h := congrArg (fun a : fieldSource L ⟶ B.variety => a.left ≫ e) eq'
      change ((P u).left ≫ (B.multiplication N).left) ≫ e =
        ((P b).left ≫ (B.multiplication N).left) ≫ e at h
      rw [Category.assoc,Category.assoc] at h
      exact h
  letI : NoetherianSpace ↥(fwBase A s k) := B.noetherian_space
  have avoid (Z : Set (fwBase A s k)) (hz : IsClosed Z) (hp : 0 < topologicalKrullDim Z) :
      ∃ v : Spec (.of L) ⟶ space I L, v ≫ projection I L = 𝟙 _ ∧ v ≠ y ∧
        ∃ a ∈ Z, F a = v (⊥ : PrimeSpectrum L) := by
    obtain ⟨u,hu,i,hi⟩ := n9_positive_dimensional_avoidance A s k N hN milne Z hz hp b
    exact ⟨x u,pointOverBase u,fun h => hi ((same u).mp h i),fwEval A s k u,hu,rfl⟩
  obtain ⟨f,ne,miss,closed,drop⟩ := n9CutPositiveComponents (X := ↥(fwBase A s k))
    (Module.finrank L (lieSpace B.variety B.origin)) (smoothDimension B) W hw pos F F.continuous y (pointOverBase b) avoid
  refine ⟨f,ne,miss,?_⟩
  intro W'
  refine ⟨closed,drop,?_⟩
  intro u hu
  have hit : F (fwEval A s k u) = y (⊥ : PrimeSpectrum L) :=
    congrArg (fun a : Spec (.of L) ⟶ space I L => a (⊥ : PrimeSpectrum L)) ((same u).mpr hu)
  exact ⟨fun h => h.1,fun h => ⟨h,show F (fwEval A s k u) ∉
    Proj.basicOpen (grading I L) f.val by rw [hit]; exact miss⟩⟩

#print axioms n9CosetHyperplaneDimension
end Q484.Local
