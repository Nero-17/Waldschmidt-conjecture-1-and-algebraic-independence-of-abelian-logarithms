import Q484.SingleCrystal.CurveActualInput

namespace Q484.Katz
open Q484.JointCrystal Q484.Height Q484.Geometry WeierstrassCurve.Affine
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
variable {I K L : Type} [IsEmpty I] [LinearOrder I] [Field K] [NumberField K]
  [Field L] [Algebra K L] [IsGalois K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W : WeierstrassCurve.Affine K)
  [Algebra K ℂ] [IsScalarTower K L ℂ] (moving : CurvePresentation W L) (P : I → W.Point)
local notation "El" => Point (W.baseChange L)
set_option maxHeartbeats 1600000

theorem entry76_empty_relative :
    let H := (⊤ : AddSubgroup (I → El))
    letI : TopologicalSpace El := ⊥
    ∃ V : Set (adelicTate I El), IsOpen V ∧
      ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range :
        Set (adelicTate I El)) = V ∩ {x | ∀ l n, x.val l n ∈ H} := by
  intro H
  letI : TopologicalSpace El := ⊥
  refine ⟨Set.univ,isOpen_univ,?_⟩
  ext x
  constructor
  · exact fun _ => ⟨Set.mem_univ _,fun _ _ => AddSubgroup.mem_top _⟩
  · intro _
    refine ⟨0,?_⟩
    apply Subtype.ext
    funext l n i
    exact isEmptyElim i

theorem entry76_empty :
    let H := (⊤ : AddSubgroup (I → El))
    let maps := (⊤ : AddSubgroup ((I → El) →+ El))
    LinearIndependent ℤ P ∧
    (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H) ∧
    (∀ i, detectorProjection i ∈ maps) ∧
    (∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : El, f (Pi.single i z) = n • z) ∧
    (H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps) ∧
    (letI : TopologicalSpace El := ⊥
     ∃ V : Set (adelicTate I El), IsOpen V ∧
      ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range :
        Set (adelicTate I El)) = V ∩ {x | ∀ l n, x.val l n ∈ H}) := by
  intro H maps
  exact ⟨linearIndependent_empty_type,⟨1,by decide,AddSubgroup.mem_top _⟩,
    fun i => isEmptyElim i,fun _ _ i => isEmptyElim i,fun h => (h rfl).elim,
    entry76_empty_relative W moving P⟩
#print axioms entry76_empty_relative
#print axioms entry76_empty
end Q484.Katz

