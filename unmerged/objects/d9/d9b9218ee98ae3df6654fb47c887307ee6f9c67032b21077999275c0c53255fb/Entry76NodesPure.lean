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
local instance entry76NodesPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
def Entry76NodesPure
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (mark : MarkIndex I (PairIndex I) → ℂ)
    (k b : ℕ) (word : FrameWord I (PairIndex I) k)
    (initial : Set ((Fin k → Col I (PairIndex I)) → ℤ))
    (j q : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(pool r), Fact t.val.Prime] :=
  let d := (Fintype.card (Col I (PairIndex I)))^k
  let w := tensorPower k (rawFrame U V mark)
  let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
  let N := fun r => (Q484.Main.sampledIndex (F r) (pool r) (q r))^k
  fun [inst : ∀ r, NeZero (N r)] (hdv : ∀ r, ∀ t : ↥(pool r), t.val ∣ N r) =>
  ∃ (cross : Cross I (PairIndex I) ℂ) (C₀ z : ℝ) (dMin exponent cc : ℕ),
              2 ≤ dMin ∧ dMin ≤ exponent+135 ∧ 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ) ∧
              2*((k:ℝ)+65) ≤ z ∧ ((dMin+10:ℕ):ℝ) ≤ 10*z ∧
              let W' := fun r (l : ↥(pool r)) => reducedEquationLattice l.val (F r)
              (∀ (M : ℕ → IntermediateField K L)
                  (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t)),
              letI : ∀ t, FiniteDimensional K (M t) := hM
              letI : ∀ t, Normal K (M t) := hn
              letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
              letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
              letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
              letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
              (∀ t, (M t).fixingSubgroup =
                    divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) →
                (∀ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
                   (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)),
                (∀ t z, β₀ t z = reference.betti.basis (N t) (NeZero.ne _) (torsionProjection (N t)
                  (reference.b.toAddMonoidHom.comp (towerPoints K (M t) L B₀)) z)) →
                (∀ t z, β t z = moving.betti.basis (N t) (NeZero.ne _) (torsionProjection (N t)
                  (moving.b.toAddMonoidHom.comp (towerPoints K (M t) L B)) z)) →
                ∀ (C : ∀ r, ∀ l : ↥(pool r), Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
                  (h : ∀ r, ∀ l : ↥(pool r), IsCompl (W' r l) (C r l)), ∀ᶠ r in atTop,
                  ∀ [Nonempty (Fin ⌈X (Q484.Main.sampledIndex (F r) (pool r) (q r))^3⌉₊)] (haux : q r ∣ N r)
                    (z : ∀ l : ↥(pool r), C r l →ₗ[ZMod l.val] W' r l),
                    let σ := wordRepresentation k (columnProduct (I:=I) (Γ:=M r ≃ₐ[K] M r)
                      1 (doublePure (N r) (β₀ r) (β r)))
                    let m := Q484.Main.sampledIndex (F r) (pool r) (q r)
                    let event := fun g : M r ≃ₐ[K] M r =>
                      complementEvent (W' r) (C r) (h r) (fun l => reduceRepresentation (hdv r l) σ)
                        (Q484.Scales.count b r (j r)) g z
                    Nonempty (ActualColumnImage I k (-E 0 1) (pool r) (hdv r) σ) →
                    (badSet event).Nonempty →
                    WindowLetters (Fintype.equivFin (Col I (PairIndex I))).symm U V mark cross (1/(b:ℝ)) C₀ dMin exponent cc m (degree b r (j r))
                      (samplingSubgroup word (pool r) haux (hdv r) (fun l => pulledGraph (h r l) (z l))) σ event))

theorem Entry76NodesPure.actual [IsEmpty I]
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
  Entry76NodesPure W W₀ reference moving E U V mark k b word initial j q pool hdv →
    actualWindowNodes W W₀ reference moving G E R f u v sq comult i zero ex U V mark k b word initial j q pool hdv := by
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
  intro Q hQ fix β₀ β c matchB C hc
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  have sub : Subsingleton (fieldRows G L) :=
    (schemeFibreEquiv (L:=L) f u v sq).injective.subsingleton
  have hp (t) : (M t).fixingSubgroup =
      divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L) := by
    rw [fix t]
    congr 1
    apply inf_eq_right.mpr
    intro g hg
    exact ⟨fun _ _ => sub.elim _ _,sub.elim _ _,hg.2.2⟩
  filter_upwards [rest M hM hn hp β₀ β matchB.1 matchB.2.1 C hc] with r hr
  intro nonempty haux z'
  dsimp only
  rw [entry76_empty_column]
  exact hr haux z'
#print axioms Entry76NodesPure.actual
end Q484.Katz


