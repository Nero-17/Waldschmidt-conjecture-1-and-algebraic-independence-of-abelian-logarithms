import Q484.SingleCrystal.ChainShiftJet
import Q484.SingleCrystal.ChainShiftJetCoeffs
import Q484.CompareFull.ExpandAlphabet
namespace Q484.JointCrystal
open Q484.PositiveSection Q484.Height Q484.HeightFull Q484.CompareFull
open Q484.Mixed Q484.MovingCompare Q484.Smooth Q484.Local Q484.Scales
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem manyPairShiftJet {T P L : Type} [Fintype T] [Fintype P] [Field L] [NumberField L]
    {d : ℕ} (denom : T → P) (W : Fin d → T × P → MvPolynomial (T × P) L) :
    ∃ (e : ℕ) (G : ℝ), 0 ≤ G ∧
    ∀ {F Y : Type} [Field F] [NumberField F] [Algebra L F]
    [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (τ : L →+* ℂ) (ii : L) (hi : τ ii = Complex.I)
    (pt : Y → T → P → F) (n m exponent c J deg : ℕ) (R B₀ size A B H₀ : ℝ)
    (hA : 0 ≤ A)
    (geo : ChainShiftJetGeometry c R A B H₀
      (fun y (j : T × P) => pt y j.1 j.2 / pt y j.1 (denom j.1))),
    let priceQ := Real.log (max 1 B₀) + size
    let priceM := zeroWordHeight (T × P) d J deg e priceQ G
    let Djet := deg + J*e
    let Ljet := Real.log (((Djet : ℝ)+1)^Fintype.card (T × P))
    let row := priceM + H₀*Djet + Ljet
    let cap := (max 0 priceM + A*Djet + Ljet) / Real.log 2
    let budget := (priceM + (B+A)*Djet + Ljet) / Real.log 2
    ∀ bits : ℕ, 0 ≤ row →
    ballThreshold F + (⌈R^31⌉₊^2:ℕ)*row ≤ bits * Real.log 2 →
    cap ≤ m*R^(exponent+72) → (bits:ℝ) ≤ m*R^(exponent+72) → budget ≤ m*R^(exponent+72) →
    ∀ (q : ((Fin (2*n) × Fin ⌈Q484.Scales.X m^3⌉₊) × BoundedFrequency d m) → MvPolynomial (T × P) L)
      (den : ℕ),
    (∀ u, (q u).totalDegree ≤ deg) →
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀) →
    (∀ u j, ∃ a b : ℤ, (2:L)^den * (q u).coeff j = (a:L) + (b:L)*ii) →
    (den:ℝ) * Real.log 2 ≤ size →
    Nonempty (CurveShiftInput m exponent c R
      (fun u => productJet J (fun y : Multiplicative Y => jetAtPoint denom W q (pt y.toAdd) u))) := by
  obtain ⟨e,_,G,_,hG,hW⟩ := fixedW_envelope W
  refine ⟨e,G,hG,?_⟩
  intro F Y _ _ _ _ _ _ τ ii hi pt n m exponent c J deg R B₀ size A B H₀ hA geo
    priceQ priceM Djet Ljet row cap budget bits hrow hbits hcap hbit hbudget q den hdeg hcoeff hden hsize
  obtain ⟨hdq,hqenv,hqarch,_⟩ := chainShiftJetQ (F:=F) τ ii hi den q hdeg hcoeff hden
  obtain ⟨hdw,hwenv,hwarch,_⟩ := hW F
  have hprice : Real.log (max 1 B₀) + den * Real.log 2 ≤ priceQ := add_le_add le_rfl hsize
  haveI : Finite (BoundedFrequency d m) := by
    let h : BoundedFrequency d m → Fin d → Fin (m+1) × Bool := fun u j =>
      (⟨(u.val j).natAbs,Nat.lt_succ_of_le (u.property j)⟩,decide (0 ≤ u.val j))
    apply Finite.of_injective h
    intro u v huv
    apply Subtype.ext
    funext j
    have e₁ := congrArg (fun z => (z j).1.val) huv
    have e₂ := congrArg (fun z => (z j).2) huv
    simp only [h,decide_eq_decide] at e₁ e₂
    omega
  letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  exact chainShiftJet denom pt W q J deg e priceQ G A B hdq hdw (hqenv.mono (fun _ h => h) hprice)
    hwenv (fun ψ u j => (hqarch ψ u j).trans (Real.exp_le_exp.mpr hprice))
    hwarch hG hA geo m exponent bits hrow hbits hcap hbit hbudget
#print axioms manyPairShiftJet
end Q484.JointCrystal
