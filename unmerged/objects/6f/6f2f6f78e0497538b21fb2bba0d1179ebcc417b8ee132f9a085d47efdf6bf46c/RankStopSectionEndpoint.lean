import Q484.HeightFull.RankStopSectionGrid
import Q484.HeightFull.RankStopSectionEntries
import Q484.HeightFull.ChosenTowerWindow
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.HeightFull Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.QuantTheta Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.FourierCut Q484.ChartPhysical Q484.Scales Filter
open scoped Classical Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local instance sectionSingleLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype

theorem rankStopSectionEndpoint (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀)
    (Λ η : ℤ × ℤ →+ ℂ) (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ) (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (kernel : ∀ z, π z = 0 → ∃ l, z = FW.period periods l)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : K) (t : I → K) (imag : K)
    (k p v b : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : 51 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (t (windowUpperLabels I ⟨i,j⟩).val.2)) = E₀.Y (E₀.q i j)) →
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
    (W₀ : WeierstrassCurve.Affine K) (base : E → I → B) (mark : ∀ i : I, upperMarks i → B)
    (φ : B → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (vec : ZMod (m^k) → E → (Fin 2 → B) → (Fin 2 → B) → Idx → F)
    (tor : ZMod (m^k) → E → (Fin 2 → B) → (Fin 2 → B) → ∀ i, L₀ i → F)
    (P₀ Q : E) (hQ : m^k • Q = P₀)
    (basis : killedBy (m^k) E ≃+ TorsionCoords I (m^k))
    (β₀ : killedBy (m^k) B ≃+ ZMod (m^k) × ZMod (m^k))
    (z₀ : I → F) (hz₀ : ∀ i j, (gridAffineX W₀ (φ (mark i j)))⁻¹ = z₀ j.val)
    (gen : (Fin d → ZMod (m^k)) → ChosenGenerator I J → F)
    (hx : ∀ y, gen y (.inl ()) = ((y (ix.symm .scalar)).val:F)/(m^k:ℕ))
    (h₁ : ∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W₀ (φ (b l)),gridAffineY W₀ (φ (b l))] t) y)
    (h₀ : ∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ (a l)),gridAffineY W₀ (φ (a l))] t) y),
    let e := (modeColumns I).trans ix.symm
    let lift := pureExtend bb
    let γ := centerExtend γ₀
    let s := columnFlip ∘ ix
    let pts := fun y : Multiplicative (Fin d → ZMod (m^k)) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (fun _ z a b => combined (base z) (fun flag => if flag then b else a)) y.toAdd
    let values := fun y : Multiplicative (Fin d → ZMod (m^k)) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoublePhysical W₀ W₀ base mark φ φ vec tor) y.toAdd
    let ok := fun y : Multiplicative (Fin d → ZMod (m^k)) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoubleGood base mark) y.toAdd
    let u₀ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (rawWindowMoving W₀ base φ vec)
    let tor₀ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (rawWindowTorus W₀ mark φ tor)
    let R := smoothR m

    let Z := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods Λ η) lift γ) s)
    (∃ emb : B →+ G,
      (∀ i j, π (E₀.q i j) = emb (marks mark i j)) ∧
      (∀ y i, π (Z.z i (hpComplexCenter y)) = emb (pts y i)) ∧
      (∀ x, ok x → GridValues τ (values x) Z E₀
        (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)))) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P L₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let letter := fun w => rename (psiPReindex L₀) (MvPolynomial.map (algebraMap K F) (q w))
      let entries := fun w (y : Multiplicative (Fin d → ZMod (m^k))) j => if ok y then
        letterCoeff (letter w) (rawPsiCoord (gen y.toAdd) n (algebraMap K F g₂) z₀ (algebraMap K F ∘ t)
          (fun j : J => j.val.1) (fun j => j.val.2) ix (u₀ y.toAdd) (tor₀ y.toAdd) (windowPsiLabels I)) j else 0
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (M t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  let Y := fun a (l : L₀ a) => t (windowUpperLabels I ⟨a,l⟩).val.2
  filter_upwards [rankStopSectionGrid n hn ix E₀ ((modeColumns I).trans ix.symm) Λ η
    (pureExtend bb) (centerExtend γ₀) (columnFlip ∘ ix) hΩ periods fw hadd sigma period_eq zeros
    π period kernel free add g₂ Y imag k p v b hk hp hv hb ht] with m hm
  intro inst F f nf dec alg τ ζ hζ hi h₂ hY E B _ _ W₀ base mark φ vec tor P₀ Q hQ basis β₀ z₀ hz₀ gen hx h₁ h₀
    e lift γ s pts values ok u₀ tor₀ R Z M joint
  have heq : (fun y => Good (pts y) (marks mark)) = ok := by
    funext y
    unfold pts ok manyNodeDoubleRows manyNodeDoubleGood
    dsimp only
    rw [combined_good]
    simp only [Bool.forall_bool, Bool.false_eq_true, if_false, if_true]
  have hl := hm F τ ζ hζ hi h₂ hY (marks mark) pts values
  dsimp only at hl
  simp only [show ∀ y, Good (pts y) (marks mark) = ok y from fun y => congrFun heq y] at hl
  obtain ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,hleft⟩ := hl joint
  refine ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,?_⟩
  intro letter entries
  have hc : ∀ i j, gridAffineX W₀ (φ (mark i j)) = (z₀ j.val)⁻¹ :=
    fun i j => by rw [← hz₀ i j,inv_inv]
  have eq : entries = fun w y j => (∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) *
      jetAtPoint (denom L₀) (fun i => frameW g₂ Y (standardFrame (L:=K) e i)) q
        (point (ok y) (values y)) w j := by
    funext w y j
    refine rankStopSectionRaw n ix g₂ z₀ (algebraMap K F ∘ t) Y (fun _ _ => rfl)
      (gen y.toAdd) (u₀ y.toAdd) (tor₀ y.toAdd) q w j (ok y) (values y) ?_
    let a := curveModelDecode (m^k) P₀ Q hQ basis β₀ β₀ (y.toAdd ∘ ix.symm)
    exact chosenTowerWindow W₀ W₀ base mark φ φ vec tor z₀ hc (y.toAdd (ix.symm .scalar))
      (curveModelMarked (m^k) P₀ a.1) (fun j => (a.2.1 j).val) (fun j => (a.2.2 j).val)
      (gen y.toAdd) (hx y.toAdd) (h₁ y.toAdd) (h₀ y.toAdd)
  rw [eq]
  exact hleft
#print axioms rankStopSectionEndpoint
end Q484.Signed.Direct
