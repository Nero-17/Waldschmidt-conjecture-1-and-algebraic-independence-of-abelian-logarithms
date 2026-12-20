import Q484.HeightComplex.BadBudget
import Q484.Smooth.JetLayers
import Q484.PositiveSection.RegisterPhysicalBound
import Q484.SingleCrystal.ChainSignedWideNodes

namespace Q484.JointCrystal
open Q484.Scales MvPolynomial
theorem chainWideCoeff {L X U : Type} [Field L] {m D d₀ w degQ bitsQ : ℕ} {H : ℝ}
    (q : U → MvPolynomial X L)
    (hr : 1 ≤ smoothR m) (hw : w ≤ d₀+1)
    (hdeg : ∀ u, (q u).totalDegree ≤ degQ)
    (hc : ∀ (τ : L →+* ℂ) u j, ‖τ ((q u).coeff j)‖ ≤ Real.exp H)
    (hd : (degQ:ℝ) ≤ m * smoothR m^w)
    (hh : H + bitsQ * Real.log 2 ≤ m * smoothR m^w)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let P₀ := precision 0 m D
    let M := ⌈P₀ * smoothR m ^ ((d₀+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    (∀ u, (q u).totalDegree ≤ deg) ∧
    ∀ u (τ : L →+* ℂ) j, ‖τ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2 := by
  intro P₀ M deg B₀
  have eq : P₀ = (m:ℝ) := by unfold P₀ precision; rw [mul_zero,Real.rpow_zero,mul_one]
  have hM : (m:ℝ)*smoothR m^w ≤ M := by
    unfold M
    refine le_trans ?_ (Nat.le_ceil _)
    rw [eq,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hw) (Nat.cast_nonneg _)
  constructor
  · intro u
    have hn : degQ ≤ M := by exact_mod_cast hd.trans hM
    exact (hdeg u).trans (hn.trans ((Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ (by omega))))
  intro u τ j
  have he : H ≤ M := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans (hh.trans hM)
  have hc₁ : 1 ≤ ((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) := by
    have h := Real.log_nonneg hQ
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1)) (show 0 ≤ 3 + Real.log Q₀ by linarith)]
  have hb : Real.exp H ≤ B₀ := Real.exp_le_exp.mpr (he.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hc₁))
  have hf : 1 ≤ Real.exp (F₀*P₀) := Real.one_le_exp (mul_nonneg hF (eq.symm ▸ Nat.cast_nonneg m))
  exact (hc τ u j).trans (hb.trans ((le_mul_of_one_le_right (Real.exp_pos _).le hf).trans
    (le_add_of_nonneg_right (by norm_num))))
#print axioms chainWideCoeff
end Q484.JointCrystal



namespace Q484.JointCrystal
open Q484.Smooth Q484.Height
theorem chainWideBad {d N J : ℕ} [NeZero N] (hd : 0 < d) {R : ℝ} (hr : 1 ≤ R)
    (hs : ⌊R⌋₊^40 ≤ N) :
    ∃ bad : ℕ, bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card (HpGrid d N) ∧
      hpDeleted d N J R ≤ bad * (jetIndices d J).card := by
  let n := Fintype.card (HpGrid d N)
  have hnr : N ≤ n := by
    let f : ZMod N → HpGrid d N := fun z => Multiplicative.ofAdd (fun _ => z)
    have hf : Function.Injective f := fun a b h => congrArg (fun y : HpGrid d N => y.toAdd ⟨0,hd⟩) h
    simpa only [ZMod.card] using Fintype.card_le_of_injective f hf
  have hrp := zero_lt_one.trans_le hr
  let bad := ⌈(n:ℝ)/R^40⌉₊
  refine ⟨bad,?_,?_⟩
  · have h : (bad:ℝ) ≤ (n:ℝ)/R^40+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h₁ : ((⌊R⌋₊:ℝ)^40) ≤ n := by exact_mod_cast hs.trans hnr
    have h₂ : (⌊R⌋₊:ℝ)^40 ≤ R^40 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hrp.le) _
    have h₃ : (bad:ℝ)*(⌊R⌋₊:ℝ)^40 ≤ 2*n := by
      apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (⌊R⌋₊:ℝ)^40)).trans
      rw [add_mul,one_mul,two_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (n:ℝ)/R^40)).trans
        (div_mul_cancel₀ _ (by positivity)).le) h₁
    exact_mod_cast h₃
  · rw [jetIndices_card_eq]
    apply Nat.cast_le (α:=ℝ) |>.mp
    unfold hpDeleted
    apply (Nat.floor_le (by positivity)).trans
    rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_comm (bad:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
#print axioms chainWideBad
end Q484.JointCrystal


namespace Q484.JointCrystal
open Q484.Scales
theorem chainWideRates {m D d₀ k v : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ smoothR m) :
    let R := smoothR m
    let b := max (v + 3) (max (d₀+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
    let M := ⌈precision 0 m D * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    v+3 ≤ b ∧ max ⌈((d₀+1:ℕ):ℝ)⌉₊ (k+66+2) + 1 ≤ b ∧
    k+75 ≤ dBox ∧ b+7 ≤ dBox+1 ∧
    (2:ℝ)^(-((m:ℝ)*R^((d₀+1:ℕ):ℝ))) ≤ (1/2:ℝ)^(M/4) := by
  intro R b dBox M
  refine ⟨le_max_left _ _,by rw [Nat.ceil_natCast]; exact le_max_right _ _,le_max_left _ _,?_,?_⟩
  · exact Nat.succ_le_succ (le_max_right _ _)
  · have h1 : 1 ≤ R := by change 2 ≤ R at hr; linarith
    have hx : 1 ≤ (m:ℝ)*R^((d₀+1:ℕ):ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (Real.one_le_rpow h1 (by positivity))
    have hm' : (M:ℝ) ≤ (m:ℝ)*R^((d₀+1:ℕ):ℝ)+1 := by
      unfold M precision
      rw [mul_zero,Real.rpow_zero,mul_one]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have ht : ((M/4:ℕ):ℝ)*4 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 4
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
#print axioms chainWideRates
end Q484.JointCrystal




namespace Q484.JointCrystal
open Q484.Height Q484.PositiveSection
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor
variable {I K F : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [Field F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d ((wideJet k m)) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m

theorem chainWidePhysical (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    {aux d₀ v c : ℕ} {C pack C₀ B : ℝ} (hd : 0 < d) (hm : 1 ≤ m)
    (hr : 2 ≤ smoothR m) (bound : RegisterBound d d₀ m B)
    (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let R := smoothR m
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
    let cutoff := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let P₀ := precision 0 m aux
    let M₀ := ⌈P₀ * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M₀+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M₀)
    WideDyadicOutput τ ζ imag W M point (b+7) c ((d₀+1:ℕ):ℝ) C pack C₀ →
    ∃ (q : U → MvPolynomial (Unit × P J₀) K) (bitsQ bad : ℕ) (H : ℝ),
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    bad * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card G ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) ∧
    let J := wideJet k m
    let raw := fun u => productJet J (fun x : G => jetAtPoint (MarkedProjection.denom J₀) W q (point x) u)
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (pick : Fin k → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun a => M a.1) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : R₀, ∃ L E' : Matrix A₀ A₀ ℂ,
        (raw (a,activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by
  intro R b dBox cutoff P₀ M₀ deg B₀ run
  obtain ⟨q,degQ,bitsQ,A,deleted,ℓ,heq,hA,hdeg,hden,hcoeff,hsize,hheight,_,_,hl,hr1,hℓ,_,hleft,_⟩ := run
  obtain ⟨_,_,_,hw,herr⟩ := chainWideRates (D:=aux) (d₀:=d₀) (k:=k) (v:=v) hm hr
  obtain ⟨hdeg',hcoeff'⟩ := chainWideCoeff (D:=aux) q hr1 hw hdeg hcoeff hsize hheight n D₀ d₁ hQ hF
  obtain ⟨bad,hbad,hdel⟩ := chainWideBad (J:=wideJet k m) hd hr1
    ((Nat.le_mul_of_pos_left _ hl).trans hℓ)
  obtain ⟨H,hH,hH',hbound⟩ := bound
  refine ⟨q,bitsQ,bad,H,hdeg',hcoeff',hden,(le_add_of_nonneg_left hA).trans hheight,
    hbad,hH,hH',?_⟩
  intro J raw χ hχ r idx pick z hz Z₀
  refine ⟨hbound τ J (fun _ => χ) divisionQ divisionQ_bijective M hM idx
    (fun _ : Unit => activeEmbedding idx pick) () z hz,?_⟩
  intro a
  obtain ⟨L,E',he,hL,hE⟩ := hleft χ hχ a (activeFrequency (m:=m) idx pick z a)
  refine ⟨L,E',?_,hL.trans (heq ▸ hdel),fun i j => (hE i j).trans herr⟩
  have haxis : frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
      (fun t => M t.1) J a (activeFrequency (m:=m) idx pick z a) = Z₀ a := by
    simp only [Z₀, globalShiftIdeal, frequencyIdeal, activeFrequency_val idx pick z hz]
  exact he.trans (congrArg (fun mat => mat + L + E') haxis)
#print axioms chainWidePhysical
end Q484.JointCrystal




namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.PositiveSection Q484.Crystal Q484.JointCrystal
variable {I K : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field K] [NumberField K] {d : ℕ}
    [∀ i, Fintype (Labels (upperMarks (I := I)) i)]
    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : EllipticChart (Labels (upperMarks (I := I))))
    (Λ η : ℤ × ℤ →+ ℂ) (β : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "J₀" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeFrameBasis f (twistPeriods Λ η) β γ₀ (manyNodeFrameCross (fun i j => E₀.ζ (E₀.q i j)) E₀.q))
theorem chainWideNodePhysical (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v c d₀ : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hd : 0 < d) (hd₀ : 4 < d₀) (B : ℝ) (hB : 1 ≤ B) (hM : ∀ i j, ‖M₁ i j‖ ≤ B)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e (fullPeriods f (twistPeriods Λ η) β γ₀) s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameW g₂ Y (Q484.JointCrystal.signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks E₀ i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    ∀ aux : ℕ,
    let dBox := max (k+75) (b+6)
    let cutoff := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let P₀ := precision 0 m aux
    let M₀ := ⌈P₀ * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M₀+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M₀)
    ∃ (q : ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m) → MvPolynomial (Unit × P J₀) K) (bitsQ bad : ℕ) (H : ℝ),
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    bad * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) ∧
    let J := wideJet k m
    let raw := fun u => productJet J (fun x : (Multiplicative (Fin d → ZMod (m^k))) => jetAtPoint (MarkedProjection.denom J₀) W q (point x) u)
    ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (pick : Fin k → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun a => M a.1) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊), ∃ L E' : Matrix (JetIndex d (wideJet k m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (wideJet k m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
        (raw (a,activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by
  intro b
  have hb : v+3 ≤ b := le_max_left _ _
  have ht : max ⌈((d₀+1:ℕ):ℝ)⌉₊ (k+66+2) + 1 ≤ b := by
    rw [Nat.ceil_natCast]
    exact le_max_right _ _
  filter_upwards [hpSignedWideNodes f E₀ Λ η β γ₀ hΩ periods fw hadd sigma period_eq zeros π period free add g₂ Y imag k p v b c ((d₀+1:ℕ):ℝ) hk hp hv hb ht, registerPhysicalBound d hd₀ hB, eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 2)] with m run bound hm hr
  intro inst F _ _ τ ζ hζ hi h₂ hY ok values Cdel pack C₀ w R Z M W point hpack hpack' hC₀ hreserve hval hgeo aux
  have result := run F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval hgeo
  exact chainWidePhysical (v:=v) (aux:=aux) (c:=c) (C:=Cdel) (pack:=pack) (C₀:=C₀)
    τ ζ imag W M point hd hm hr bound (fun _ => hM) n D₀ d₁ hQ hF result
#print axioms chainWideNodePhysical
end Q484.Height
