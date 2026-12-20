import Q484.JointCrystal.ManyPairAtlasReplCorrected22
import Q484.JointCrystal.ManyPairAtlasMeasuredDen22
import Q484.JointCrystal.Entry75JinSplitMeasured
namespace Q484.JointCrystal
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.CompareFull Q484.Mixed Q484.Local Q484.Arch Q484.Readout
open Q484.Tensor Q484.Criterion MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 12000
set_option maxRecDepth 8192
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
variable {k d N : ℕ} [NeZero N] {β G K I₀ Slot : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    [AddCommGroup G] [Fintype I₀] [DecidableEq I₀] [Fintype Slot] [DecidableEq Slot]
    [Fintype (Col I₀ Slot)] [DecidableEq (Col I₀ Slot)]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (w : (Fin k → Fin d) → MvPolynomial (MarkParam I₀ Slot) K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))
local notation "X₀" => (JetIndex d J₀ × G)

theorem entry76RealRows25
    [Nonempty (JetIndex d J₀)] [Fintype (BoundedFrequency d m)]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base K]
    (ell : ℕ) [Fact ell.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(ell : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation K)
    (R : ℝ) (hr : 2 ≤ R) (c s₀ : ℕ) (hc : (s₀:ℝ) ≤ R^64) (costU recv arch : ℝ)
    (a : (BoundedFrequency d m) → G → (Fin d → ℕ) → K)
    (data : jetRowCosts ell place J₀ (fun u y k (_ : Unit) => a u y k) R c costU recv arch)
    (row col : Slot → I₀)
    (poly : (BoundedFrequency d m) → G → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ Slot) K)
    (polyCost polyRecv polyArch : ℝ)
    (pdata : jetRowCosts ell place J₀ (fun u y k mulT => (poly u y k).coeff mulT) R s₀ polyCost polyRecv polyArch)
    (hv : 0 ≤ recvHeight)
    (prec amp : ℝ) (hP : 0 ≤ prec) (hM : 0 ≤ amp)
    (hsize : recv ≤ amp) (hbc : recvHeight + R^192 ≤ amp) :
    ∀ {b : ℕ}, 0 < b → (∀ i, clearsGrid b (w i)) → ζ ^ N = 1 →
    let W := ↥(primesOverFinset place (𝓞 K))
    let Y := JetIndex d J₀ × G
    let recvK := receiveField K ell place
    let σ := fun v : W => algebraMap K (recvK v)
    let raw := fun u => productJet J₀ (a u)
    ∀ (x : ∀ v : W, MarkParam I₀ Slot → recvK v) (shift : W → Equiv.Perm G)
      (except : W → (BoundedFrequency d m) → Finset G),
    let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    let e := ⌈amp / (Real.log ell / Real.log 2)⌉₊
    let mulT := 2 * e + ⌈40 * prec / (Real.log ell / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ v (a u y j) - eval (x v)
        (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤ (2:ℝ)^(-40*prec)) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recvHeight) →
    ∀ {D : ℕ}, (∀ u y k, (∑ t, k t) ≤ J₀ → (poly u y k).totalDegree ≤ D) →
    ∀ (B : ℝ), 1 ≤ B → 200 + 16 * Real.log ell ≤ R →
    amp ≤ B → prec ≤ B → ballThreshold K ≤ B → polyArch ≤ B →
    (Fintype.card Y : ℝ) ≤ (2:ℝ)^B →
    ((D:ℝ)+1)^Fintype.card (MarkParam I₀ Slot) ≤ (2:ℝ)^(B*R) →
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y K, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (s₀:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J₀ (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold K) * (ell:ℝ)^mulT / (ell:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log ell + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y K, ∃ lift : W → (BoundedFrequency d m) → Matrix Y Y K,
    let repl : W → (BoundedFrequency d m) → Matrix Y Y (MvPolynomial (MarkParam I₀ Slot) K) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : K →+* MvPolynomial (MarkParam I₀ Slot) K) + (lift v u).map C
    let family : K → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, (repl v u i j).totalDegree ≤ D) ∧
    (∀ v (τ : K →ₐ[ℚ] ℂ) u i, ∑ j, nodeMass τ 1 (repl v u i j) ≤
      (2:ℝ)^(B*R^2)) ∧
    (∀ (τ : K →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : K →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧
    ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ)) ∧
    (∀ v u i j, localPair ((2:ℝ)^amp) ((2:ℝ)^(-40*prec)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) ((repl v u i j))))) ∧
    let t := J + full.card * (m-1)
    let n := Fintype.card (Fin k × β → G) * b ^ t * t.factorial
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 +
      (Fintype.card X₀ : ℝ) * (2 * (c:ℝ) + 2 * (s₀:ℝ))) ∧
    ∃ E : Ideal (𝓞 K), E ≠ ⊥ ∧ (∀ u i j, IdealClears E ((raw u * U) i j)) ∧
      let den := E * Ideal.span {(n : 𝓞 K)}
      den ≠ ⊥ ∧ normalizedLogNorm den ≤ costU + 2 * polyCost + 2 * (e:ℝ) * Real.log ell + Real.log (n:ℝ) ∧
      ∀ (v : W) (l : SingleAlphabet (Fin k × β) d m) (i j : Rows),
        gridIdealClear den (modelReplacement P full m J J₀ (fun _ => repl v) w χ ζ q l i j) := by
  intro b hb hw hroot W Y recvK σ raw x shift except op mask e mulT deleted hbad ht hraw D hd B hB hR hH hP₀ ht₀ harch hi hs archT costT
  obtain ⟨T,hT,U,lift,rest⟩ := entry75JinSplitMeasured (I:=G) (J:=J₀) ell place recvHeight fw R hr
    c s₀ hc costU recv arch a data row col poly polyCost polyRecv polyArch pdata hv
    prec amp hP hM hsize hbc x shift except deleted hbad ht hraw hd
  have hp := (Fact.out : ell.Prime).one_lt
  have hr₅ : 5 ≤ R := by linarith [Real.log_nonneg (show (1:ℝ) ≤ ell by exact_mod_cast hp.le)]
  let liftSize := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold K) * (ell:ℝ)^mulT / (ell:ℝ)^e)^2
  have hx : (2:ℝ)^B + liftSize ≤ (2:ℝ)^(B*R) := manyPairLiftArch hp hB hR hH hP₀ ht₀ hi
  have ha : archT ≤ (2:ℝ)^B := Real.rpow_le_rpow_of_exponent_le (by norm_num) harch
  have hpos : 0 ≤ archT + liftSize := by unfold archT liftSize; positivity
  refine ⟨T,hT,U,lift,rest.1,?_,rest.2.2.2.2.2.2.2.1,rest.2.2.2.2.2.2.2.2.1,
    rest.2.2.2.2.2.2.2.2.2.2.1,rest.2.2.2.2.1,rest.2.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  · intro v τ u i
    refine (rest.2.1 v τ u i).trans ?_
    refine (mul_le_mul hi (mul_le_mul hs ((add_le_add ha (le_refl liftSize)).trans hx)
      hpos (by positivity)) (mul_nonneg (by positivity) hpos) (by positivity)).trans ?_
    simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsq : 1 + (R + R) ≤ R^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ B by linarith)]
  exact manyPairAtlasMeasuredDen22 P full m J J₀ w χ ζ q poly a shift except T U lift
    R costU polyCost hr ell e s₀ c deleted hT rest.2.2.2.2.1 rest.2.2.2.2.2.1 hb hw hroot rest.2.2.1
#print axioms entry76RealRows25
end Q484.JointCrystal
