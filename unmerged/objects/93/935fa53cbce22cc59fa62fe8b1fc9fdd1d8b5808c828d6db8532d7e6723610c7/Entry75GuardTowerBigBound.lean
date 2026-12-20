import Q484.SignedDirection.Entry75GuardRowsBigBound
import Q484.JointCrystal.CurveZariskiCost
import Q484.HeightGrid.OrbitUnramified
open CategoryTheory.Limits
open Q484.Height
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Filter Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

open Q484.AddGraph Q484.Projection.ProjectiveChart

open Q484.Crystal Q484.Stopping Q484.Criterion Q484.General Q484.Scales Q484.SingleCrystal Q484.Upper
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
theorem entry75GuardTowerBigBound
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    {C : PairIndex I → Over (Spec (.of K))}
    (p : ∀ j, C j ⟶ A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ C))
    (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ j, GrpObj (C j)] [∀ j, IsCommMonObj (C j)]
    [∀ j, IsMonHom (p j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π C j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ C j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ p j = 1)
    (ex : ∀ j U (a : U ⟶ C j), a ≫ p j = 1 → ∃ b, b ≫ i j = a)
    {J : Type} [Fintype J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e]
    (he : e ≫ projection J K = A.variety.hom)
    (sections : ∀ j (a : A.variety.left), ∃ V : A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource A.variety V ⟶ C j, s ≫ p j = openArrow A.variety V)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (M : ℕ → IntermediateField K L)
    [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
    [∀ t, IsScalarTower ℚ K (M t)]
    (N m : ℕ → ℕ) [∀ t, NeZero (N t)] (k b : ℕ)
    (hn : ∀ t, N t ≤ m t ^ k)
    (hd : ∀ t, Module.finrank K (M t) ≤ N t ^ b)
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (ker : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
      divStabilizer K L (N t) (0 : fieldRows B.variety L) ⊓
      divStabilizer K L (N t) (0 : fieldRows A.variety L))

    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (L₀ w bound : ℕ) (beta gamma delta c alpha r : ℝ) (hα : 0 < alpha) (hr₀ : 0 ≤ r)
    {deg : ℕ → ℕ} (paper : PaperScale m deg) (hk : 2 ≤ k) (hb : 11 ≤ bound) (hβ : r+1 < beta)

    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F) :
    ∀ᶠ a in atTop, ∀ {I T₀ : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field T₀] [CharZero T₀]
      (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
      (mp : MarkIndex I (PairIndex I) → T₀) (B : Matrix (Fin 2) (Fin 2) T₀)
      (U : Matrix (Fin 2) (Fin 2) ℂ) (F : Set (FrameWord I (PairIndex I) (2 * degreeBound p) → ℤ))
      {n : ℕ} (y : Node I (PairIndex I) n) (cross : Node I (PairIndex I) n → Cross I (PairIndex I) ℂ)
      (c₀ z : Cross I (PairIndex I) T₀),
    let sub := equationSpace ℂ F
    let form := frameForm (Q484.JointCrystal.coeff p)
    let jet := physicalJet (2 * degreeBound p) U cross (gridValue p) y
    (sub ⊓ LinearMap.ker form.toLinearMap < sub →
      ∀ v : Node I (PairIndex I) n → FrameTensor I (PairIndex I) (2 * degreeBound p),
      (∀ i, v i ∈ sub) → (∀ i, form (v i) = 0) →
      (∀ i, ‖jet i - v i‖ ≤ ((2:ℝ)^((m a)^4))⁻¹) →
      entry75GuardEstimatesBigBound prime place k L₀ w bound beta gamma delta c alpha r (m a) (deg a) ↥(M a)
        (receivingJet p mp B c₀ z y = Q484.Readout.pureCoordinates (2 * degreeBound p)
          (jetDirection I (PairIndex I) T₀))) →
    WindowDyadicRows prime place k (k*(b+1)+1) (k*(b+1)+1) L₀ w bound beta gamma delta c
      (upperQ alpha (m a) (deg a)) p mp B U F (m a) y cross c₀ z := by

  obtain ⟨C₀,hC⟩ := curve_zariski_cost G R A B p u v sq comult i zero ex e he sections
    hgA hgB hetA hetB M N m k b paper.m_top hn hd Q hQ ker
    (fun t T => orbit_different_bound K (M t) T)
  exact entry75GuardRowsBigBound prime place k L₀ w bound beta gamma delta c alpha r hα hr₀ (b+1)
    paper hk hb hβ (fun t => ↥(M t)) ball ⟨C₀,hC.mono fun _ h => h.2.2.1⟩
#print axioms entry75GuardTowerBigBound
end Q484.JointCrystal
