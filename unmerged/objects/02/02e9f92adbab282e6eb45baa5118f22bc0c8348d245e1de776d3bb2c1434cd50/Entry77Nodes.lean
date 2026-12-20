import Q484.Katz.Entry76NodesPure
import Q484.SingleCrystal.ChosenWindowNodes
import Q484.SingleCrystal.CurveActualInput
import Q484.Katz.Entry76Nodes
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 2400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry77NodesPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
theorem entry77Nodes [IsEmpty I]
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex I (PairIndex I) → ℂ)
    (k b : ℕ) (word : FrameWord I (PairIndex I) k)
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime]
    :
  let d := (Fintype.card (Col I (PairIndex I)))^k
  let w := tensorPower k (rawFrame U V mark)
  let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
  let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
  ∀ [inst : ∀ r, NeZero (N r)] (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r),
  chosenWindowNodes W W₀ reference moving G E R f u v sq comult i zero ex U V mark k b word initial j q pool hdv →
    Entry76NodesPure W W₀ reference moving E U V mark k b word initial j q pool hdv := by
  intro d w F N inst hdv h
  obtain ⟨cross,C₀,z,dMin,exponent,cc,h₁,h₂,h₃,h₄,h₅,rest⟩ := h
  refine ⟨cross,C₀,z,dMin,exponent,cc,h₁,h₂,h₃,h₄,h₅,?_⟩
  intro W' M hM hn
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  intro fix β₀ β match₀ match₁ C hc
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  have sub : Subsingleton (fieldRows G L) :=
    (schemeFibreEquiv (L:=L) f u v sq).injective.subsingleton
  letI sm (t : ℕ) : Subsingleton (schemePoints G (Over.mk (fieldSpecMap K (M t)))) :=
    (schemeFibreEquiv (L:=↥(M t)) f u v sq).injective.subsingleton
  let Q := fun t => (0 : schemePoints G (Over.mk (fieldSpecMap K (M t))))
  have hQ (t) : N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R :=
    (sm t).elim _ _
  have hp (t) : (M t).fixingSubgroup =
      divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
      divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L) := by
    rw [fix t]
    congr 1
    symm
    apply inf_eq_right.mpr
    intro g hg
    exact ⟨fun _ _ => sub.elim _ _,sub.elim _ _,hg.2.2⟩
  let basis (t : ℕ) : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+
      TorsionCoords I (N t) :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun z => Subtype.ext ((sm t).elim _ _)
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  obtain ⟨Q',hQ',c',_,points⟩ := rest M hM hn Q hQ hp β₀ β basis
    ⟨match₀,match₁,fun _ _ => Subsingleton.elim _ _,fun _ _ _ _ => Subsingleton.elim _ _⟩
  filter_upwards [points C hc] with r hr
  intro nonempty haux z'
  have he := hr haux z'
  dsimp only at he
  rw [entry76_empty_column] at he
  exact he

#print axioms entry77Nodes
end Q484.Katz
