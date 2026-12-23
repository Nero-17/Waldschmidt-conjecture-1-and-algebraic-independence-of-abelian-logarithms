import Q484.Projection.RatioOpen
import Q484.Projection.VeroneseTransition
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection.N6Coordinate
open ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

variable {K I : Type} [Field K] {X : Scheme.{0}} (e : X ⟶ space I K)

abbrev patch (j : I) := e ⁻¹ᵁ U K j

def value (W : X.Opens) (j : I) (hj : W ≤ patch e j) (k : I) : Γ(X,W) :=
  e.appLE (U K j) W hj (sectionEquiv K j (ratio K j k))

theorem diag (W : X.Opens) (j : I) (hj : W ≤ patch e j) :
    value e W j hj j = 1 := by
  unfold value
  rw [ratio_diag, map_one, map_one]

theorem changeChart (W : X.Opens) (i j k : I)
    (hi : W ≤ patch e i) (hj : W ≤ patch e j) :
    value e W i hi k = value e W i hi j * value e W j hj k := by
  have h : W ≤ e ⁻¹ᵁ overlap K i j := by
    rw [overlap_eq, Scheme.Hom.preimage_inf]
    exact le_inf hi hj
  have aux (a b : I) (hab : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial I K) =
      MvPolynomial.X a * MvPolynomial.X b) (ha : W ≤ patch e a) (t : I) :
      e.appLE (overlap K i j) W h (ratioRes K i j a b hab t) = value e W a ha t := by
    exact ConcreteCategory.congr_hom
      (e.map_appLE h (homOfLE (overlap_le K i j a b hab)).op) (sectionEquiv K a (ratio K a t))
  have eqn := congrArg (fun z => e.appLE (overlap K i j) W h z) (ratio_transition K i j k)
  dsimp only at eqn
  rw [map_mul, aux i j rfl hi, aux i j rfl hi, aux j i (mul_comm _ _) hj] at eqn
  exact eqn

/-- On a subopen of a standard chart, the inverse image of the
tautological line in the trivial vector bundle. All available pivots
are tested, with no pivot chosen in the definition. -/
def line (W : X.Opens) : Submodule ↥Γ(X,W) (I → ↥Γ(X,W)) where
  carrier := {v | ∀ j (hj : W ≤ patch e j) k, v k = v j * value e W j hj k}
  zero_mem' := by intro j hj k; simp
  add_mem' := by
    intro v w hv hw j hj k
    change v k + w k = (v j + w j) * _
    rw [add_mul, ← hv j hj k, ← hw j hj k]
  smul_mem' := by
    intro a v hv j hj k
    change a * v k = a * v j * _
    rw [hv j hj k, mul_assoc]

def point (W : X.Opens) (j : I) (hj : W ≤ patch e j) : line e W :=
  ⟨value e W j hj, fun l hl k => changeChart e W j l k hj hl⟩

theorem expand (W : X.Opens) (j : I) (hj : W ≤ patch e j) (v : line e W) :
    v = v.val j • point e W j hj := by
  apply Subtype.ext
  funext k
  exact v.property j hj k

def coordinate (W : X.Opens) (k : I) : Module.Dual ↥Γ(X,W) (line e W) :=
  (LinearMap.proj k).comp (line e W).subtype

/-- The projective tautological vector on D(X_j), before applying e. -/
def projectivePoint (K : Type) [Field K] (j : I) :
    line (𝟙 (space I K)) (U K j) :=
  point (𝟙 (space I K)) (U K j) j le_rfl

theorem projectivePoint_val (j k : I) :
    (projectivePoint K j).val k = sectionEquiv K j (ratio K j k) := by
  change (𝟙 (space I K) : _ ⟶ _).appLE (U K j)
    ((𝟙 (space I K) : _ ⟶ _) ⁻¹ᵁ U K j) le_rfl (sectionEquiv K j (ratio K j k)) = _
  simp only [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
  rfl

/-- Scalar extension on the dual tautological line, defined by applying
the actual scheme map to the value on the normalized projective vector. -/
def pullDual (W : X.Opens) (j : I) (hj : W ≤ patch e j)
    (f : Module.Dual ↥Γ(space I K,U K j) (line (𝟙 (space I K)) (U K j))) :
    Module.Dual ↥Γ(X,W) (line e W) :=
  e.appLE (U K j) W hj (f (projectivePoint K j)) • coordinate e W j

theorem pullDual_coordinate (W : X.Opens) (j : I) (hj : W ≤ patch e j) (k : I) :
    pullDual e W j hj (coordinate (𝟙 (space I K)) (U K j) k) =
      coordinate e W k := by
  apply LinearMap.ext
  intro v
  change e.appLE (U K j) W hj ((projectivePoint K j).val k) * v.val j = v.val k
  rw [projectivePoint_val, mul_comm]
  exact (v.property j hj k).symm

/-- The pulled-back coordinate generates freely, including on every
subopen. This uses only the morphism e and the coordinate equations. -/
theorem pulledBasis (W : X.Opens) (j : I) (hj : W ≤ patch e j) :
    Function.Bijective (fun r : Γ(X,W) =>
      r • pullDual e W j hj (coordinate (𝟙 (space I K)) (U K j) j)) := by
  rw [pullDual_coordinate]
  have ev (r : Γ(X,W)) : (r • coordinate e W j) (point e W j hj) = r := by
    change r * value e W j hj j = r
    rw [diag, mul_one]
  constructor
  · intro r t h
    exact (ev r).symm.trans ((LinearMap.congr_fun h (point e W j hj)).trans (ev t))
  · intro f
    refine ⟨f (point e W j hj), ?_⟩
    apply LinearMap.ext
    intro v
    rw [expand e W j hj v, map_smul, map_smul, ev]

/-- Identification of the original L with the dual of the tautological
line pulled back along e, on the basis of opens lying in a chart.
Naturality is stated for arbitrary paired sections and vectors.
There are no chosen generators of L or change-of-basis data. -/
structure IsPullbackOne (L : X.Modules) where
  dual : ∀ (W : X.Opens), (∃ j, W ≤ patch e j) →
    (↥Γ(L,W) ≃ₗ[↥Γ(X,W)] Module.Dual ↥Γ(X,W) (line e W))
  natural : ∀ (W V : X.Opens) (h : V ≤ W) (hw : ∃ j, W ≤ patch e j)
    (hv : ∃ j, V ≤ patch e j) (s : Γ(L,W)) (v : line e W) (u : line e V),
    (∀ k, X.presheaf.map (homOfLE h).op (v.val k) = u.val k) →
    dual V hv (L.presheaf.map (homOfLE h).op s) u =
      X.presheaf.map (homOfLE h).op (dual W hw s v)

variable {e} {L : X.Modules} (D : IsPullbackOne e L)

def sectionOn (W : X.Opens) (hw : ∃ j, W ≤ patch e j) (k : I) : Γ(L,W) :=
  (D.dual W hw).symm (coordinate e W k)

theorem evalSection (W : X.Opens) (hw : ∃ j, W ≤ patch e j) (k : I) (v : line e W) :
    D.dual W hw (sectionOn D W hw k) v = v.val k := by
  rw [sectionOn, LinearEquiv.apply_symm_apply]
  rfl

theorem detect (W : X.Opens) (j : I) (hj : W ≤ patch e j) (s t : Γ(L,W))
    (h : D.dual W ⟨j,hj⟩ s (point e W j hj) =
      D.dual W ⟨j,hj⟩ t (point e W j hj)) : s = t := by
  apply (D.dual W ⟨j,hj⟩).injective
  apply LinearMap.ext
  intro v
  rw [expand e W j hj v, map_smul, map_smul, h]

theorem restrictSection (W V : X.Opens) (h : V ≤ W) (j : I) (hj : W ≤ patch e j)
    (k : I) :
    L.presheaf.map (homOfLE h).op (sectionOn D W ⟨j,hj⟩ k) =
      sectionOn D V ⟨j,h.trans hj⟩ k := by
  have res (a : I) : X.presheaf.map (homOfLE h).op ((point e W j hj).val a) =
      (point e V j (h.trans hj)).val a :=
    ConcreteCategory.congr_hom (e.appLE_map hj (homOfLE h).op) (sectionEquiv K j (ratio K j a))
  apply detect D V j (h.trans hj)
  rw [D.natural W V h ⟨j,hj⟩ ⟨j,h.trans hj⟩ _ _ _ res, evalSection, evalSection]
  exact res k

def frame (j : I) : Γ(L, patch e j) := sectionOn D (patch e j) ⟨j,le_rfl⟩ j

theorem frame_pullback (j : I) :
    D.dual (patch e j) ⟨j,le_rfl⟩ (frame D j) =
      pullDual e (patch e j) j le_rfl (coordinate (𝟙 (space I K)) (U K j) j) := by
  rw [pullDual_coordinate, frame, sectionOn, LinearEquiv.apply_symm_apply]

theorem basis (j : I) :
    Function.Bijective (fun r : Γ(X,patch e j) => r • frame D j) := by
  let f := D.dual (patch e j) ⟨j,le_rfl⟩
  have eqn (r : Γ(X,patch e j)) : f (r • frame D j) =
      r • pullDual e (patch e j) j le_rfl (coordinate (𝟙 (space I K)) (U K j) j) := by
    unfold f
    rw [map_smul, frame_pullback]
  have hb := pulledBasis e (patch e j) j le_rfl
  constructor
  · intro r t h
    exact hb.1 ((eqn r).symm.trans ((congrArg f h).trans (eqn t)))
  · intro s
    obtain ⟨r,hr⟩ := hb.2 (f s)
    exact ⟨r,f.injective ((eqn r).trans hr)⟩

theorem identify (j k : I) :
    L.presheaf.map (homOfLE (inf_le_right : patch e j ⊓ patch e k ≤ patch e k)).op
      (frame D k) =
    X.presheaf.map (homOfLE (inf_le_left : patch e j ⊓ patch e k ≤ patch e j)).op
      (e.app (U K j) (sectionEquiv K j (ratio K j k))) •
    L.presheaf.map (homOfLE (inf_le_left : patch e j ⊓ patch e k ≤ patch e j)).op
      (frame D j) := by
  let W := patch e j ⊓ patch e k
  have hj : W ≤ patch e j := inf_le_left
  have hk : W ≤ patch e k := inf_le_right
  unfold frame
  rw [restrictSection D _ W hk k le_rfl, restrictSection D _ W hj j le_rfl]
  apply detect D W j hj
  rw [map_smul, LinearMap.smul_apply, evalSection, evalSection]
  change value e W j hj k = value e W j hj k * value e W j hj j
  rw [diag, mul_one]

theorem existsCoordinate (k : I) :
    ∃ s : Γ(L,⊤), ∀ j, L.presheaf.map (homOfLE (le_top : patch e j ≤ ⊤)).op s =
      sectionOn D (patch e j) ⟨j,le_rfl⟩ k := by
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  have cov : (⊤ : X.Opens) ≤ ⨆ j, patch e j := by
    intro x _
    have hx : e x ∈ ⨆ j : I, U K j := by rw [ProjectiveChart.cover]; trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩
  refine (F.existsUnique_gluing' (patch e) ⊤ (fun _ => homOfLE le_top) cov
    (fun j => sectionOn D (patch e j) ⟨j,le_rfl⟩ k) ?_).exists
  intro i j
  let W := patch e i ⊓ patch e j
  have hi : W ≤ patch e i := inf_le_left
  have hj : W ≤ patch e j := inf_le_right
  exact (restrictSection D _ W hi i le_rfl k).trans (restrictSection D _ W hj j le_rfl k).symm

def pullCoordinate (i : I) : Γ(L,⊤) := (existsCoordinate D i).choose

theorem pullCoordinate_restrict (i j : I) :
    L.presheaf.map (homOfLE (le_top : patch e j ≤ ⊤)).op (pullCoordinate D i) =
      sectionOn D (patch e j) ⟨j,le_rfl⟩ i :=
  (existsCoordinate D i).choose_spec j

theorem distinguished (i : I) (h : Γ(L,⊤)) (hi : pullCoordinate D i = h) :
    L.presheaf.map (homOfLE (le_top : patch e i ≤ ⊤)).op h = frame D i := by
  rw [← hi]
  exact pullCoordinate_restrict D i i

/-- Nonvanishing tested by the local pairings with normalized vectors. -/
def nonvanishing (s : Γ(L,⊤)) : X.Opens :=
  ⨆ j : I, X.basicOpen (D.dual (patch e j) ⟨j,le_rfl⟩
    (L.presheaf.map (homOfLE (le_top : patch e j ≤ ⊤)).op s)
    (point e (patch e j) j le_rfl))

theorem distinguishedOpen (i : I) (h : Γ(L,⊤)) (hi : pullCoordinate D i = h) :
    nonvanishing D h = patch e i := by
  subst h
  have chart (j : I) :
      X.basicOpen (D.dual (patch e j) ⟨j,le_rfl⟩
        (L.presheaf.map (homOfLE (le_top : patch e j ≤ ⊤)).op (pullCoordinate D i))
        (point e (patch e j) j le_rfl)) = patch e j ⊓ patch e i := by
    rw [pullCoordinate_restrict, evalSection]
    change X.basicOpen (value e (patch e j) j le_rfl i) = _
    rw [value, Scheme.basicOpen_appLE, ratio_basicOpen, Scheme.Hom.preimage_inf]
    unfold patch
    rw [← inf_assoc, inf_idem]
  unfold nonvanishing
  simp_rw [chart]
  exact le_antisymm (iSup_le fun _ => inf_le_right)
    (le_iSup_of_le i (le_inf le_rfl le_rfl))

end
end Q484.Projection.N6Coordinate
