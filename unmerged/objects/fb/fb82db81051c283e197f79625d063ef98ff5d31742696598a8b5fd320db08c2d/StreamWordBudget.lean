import Q484.SingleCrystal.DyadicStreamJoinedWord
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
theorem streamWordBudget {k u m C : ℕ} {R cost arch : ℝ}
    (hr : 5 ≤ R) (hm : 1 ≤ m)
    (hk : (k:ℝ) ≤ R) (hl : ((k*(3*2^k):ℕ):ℝ) ≤ R)
    (hu : (u:ℝ) ≤ (m:ℝ)*R^C)
    (ha : arch ≤ (m:ℝ)*R^C)
    (hc : cost ≤ (m:ℝ)*R^C) :
    let logCost := (m:ℝ)*R^(C+3)
    ((k*(3*2^k):ℕ):ℝ)*((k:ℝ)*cost) ≤ logCost*Real.log 2 ∧
    ((k*(3*2^k):ℕ):ℝ)*((u:ℝ)+(k:ℝ)*((u:ℝ)+arch+1)+1) ≤ logCost := by
  intro logCost
  let B := (m:ℝ)*R^C
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 ≤ R := zero_le_one.trans hr1
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ hr1)
  have hb0 : 0 ≤ B := zero_le_one.trans hb
  have he : logCost = B*R^3 := by unfold logCost B; rw [pow_add,mul_assoc]
  rw [he]
  constructor
  · calc
      _ ≤ R*(R*B) := by
        apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k)) (Nat.cast_nonneg _))
        gcongr
      _ ≤ B*R^3*Real.log 2 := by
        have ht : 1 ≤ R*Real.log 2 := by
          have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
        linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ B*R^2 by positivity)]
  · have hinner : (u:ℝ)+(k:ℝ)*((u:ℝ)+arch+1)+1 ≤ R^2*B := by
      calc
        _ ≤ B+R*(B+B+B)+B := by
          have hi : (u:ℝ)+arch+1 ≤ B+B+B := add_le_add (add_le_add hu ha) hb
          exact add_le_add (add_le_add hu (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k) |>.trans
            (mul_le_mul_of_nonneg_right hk (by positivity)))) hb
        _ ≤ R^2*B := by
          have hh : 1+R*3+1 ≤ R^2 := by nlinarith
          linarith only [mul_le_mul_of_nonneg_right hh hb0]
    exact (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hl (show 0 ≤ R^2*B by positivity)).trans (by ring_nf; exact le_rfl))

#print axioms streamWordBudget

theorem dyadicStreamJoinedBudget {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) (q : ℕ) {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) (hk : 2 ≤ k) :
    ∀ᶠ a in atTop,
    let precision := seq a
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀
    (receiving : Prop)
     {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
    {H m : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (scale : ℝ) (hB : 1 ≤ ((2:ℝ)^(precision^bound)))
    (hw : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hw' : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) ≤ 2^(2^(auxU k precision):ℕ))
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ ((auxU k precision):ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ (auxU k precision))
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hd : budget ≤ 2^(2^(auxU k precision):ℕ))


    {X Ξ : Type} [Fintype X] [DecidableEq X]
    {Z : Type}
    (P : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (raw₀ : Z → Matrix X X F) (degree : ℕ) (mass₀ local₀ prec₀ : ℝ)
    (D₀ : Ideal (𝓞 F)) (hD : D₀ ≠ ⊥)
    (hd₀ : ∀ w z i j, (P w z i j).totalDegree ≤ degree)
    (hc₀ : ∀ w z i j, gridIdealClear D₀ (P w z i j))
    (ha₀ : ∀ w (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (P w z i j) ≤ mass₀)
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (hp₀ : ∀ v z i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
      (algebraMap F (receiveField F prime place v) (raw₀ z i j))
      (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (P v z i j))))
    (hm₀ : 0 ≤ local₀) (slack : local₀*k ≤ 40*(prec₀-scale))
    (expand : Ξ → List Z) (hl : ∀ a, (expand a).length ≤ k)
    (raw : Ξ → Matrix X X F) (hR : ∀ a, raw a = ((expand a).map raw₀).prod),
    let polyL := fun w a => ((expand a).map (P w)).prod
    let d₀ := k*degree
    let mass := (max 1 mass₀)^k
    let ideal := D₀^k
    let localM := local₀*(k+1)
    ∀ {m₂ : ℕ} (W : ℝ) (m₀ C₀ : ℕ) (radius : ℝ),
    let logCost := (m₀:ℝ)*radius^(C₀+3)
    let M := gridM (auxU k precision) ⌊W⌋₊
    let T := gridT (auxU k precision) ⌈logCost⌉₊
    let bits₀ := gridBits (auxU k precision) ⌊W⌋₊ ⌈logCost⌉₊
    let rank := coordinateRank H m N s x ((Fintype.card X:ℝ) / smoothR precision^10)
    ∀

    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (r₁ : ℕ) (bound₀ B₁ b₁ gap large : ℝ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (fiber : ∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ (node : MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (streamLetters (primesOverFinset place (𝓞 F)) polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode J Copies I (auxU k precision) r₁ x bound₀ B₁ b₁ gap)
    (hlarge : 1 ≤ large) (hgap : 0 ≤ gap) (hb₁ : b₁ + gap ≤ large) 
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (hcost : rank ≤ r₁)
    (ε : ℝ)
    (herr : 0 ≤ ε) (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁)

    (hρ : ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*(((auxU k precision):ℝ)^500)⁻¹⌋₊ ≤ ρ)
    [NeZero N]  {Rows Cols : Type}
    [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
    (emb : F →ₐ[ℚ] ℂ)
    (rowEquiv : X ≃ Fin H × Rows) (f : (Fin m → Fin N) ↪ Cols)
    (A : Matrix Rows Cols ℂ) (D : Matrix Cols Rows ℂ)
    (hda : D * A = 1)
    (hA : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^W) (hdA : ∀ i j, ‖D i j‖ ≤ (2:ℝ)^W)
    (hW : 0 ≤ W) (hH : 0 < H) (hmp : 0 < m)
    (hdim : Fintype.card X ≤ 2^((auxU k precision)/2)) (hn : m*s+1 ≤ auxU k precision)
    (principal : Fin (m*s) × Bool → ℤ → Matrix X X ℂ)
    (hE : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift rowEquiv (fullWaveTerm f A D t shift) - principal t shift).rank : ℝ) ≤ (Fintype.card X:ℝ) / smoothR precision^10)
    (he : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖principal t shift i j - emb (((digitsOf t shift).map raw).prod i j)‖ ≤ 1 / (2:ℝ)^(gridP (auxU k precision) ⌊W⌋₊ + auxU k precision + 2))
    (arch cost : ℝ)
    (hraw : ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ normalizedLogNorm I ≤ cost ∧
        (∀ z i j, IdealClears I (raw₀ z i j)) ∧
        ∀ z (σ : F →+* ℂ) i j, ‖σ (raw₀ z i j)‖ ≤ (2:ℝ)^arch)
    (harch : 0 ≤ arch)
    (hradius : 5 ≤ radius) (hm₁ : 1 ≤ m₀)
    (hk₁ : (k:ℝ) ≤ radius) (hlen : ((k*(3*2^k):ℕ):ℝ) ≤ radius)
    (hu₁ : (auxU k precision:ℝ) ≤ (m₀:ℝ)*radius^C₀)
    (ha₁ : arch ≤ (m₀:ℝ)*radius^C₀)
    (hc₁ : cost ≤ (m₀:ℝ)*radius^C₀),
    let opBound := (1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 ((((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1:ℕ):ℝ))^(k*(3*2^k)*d₀)
    let dim := Fintype.card X
    let loss := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * large)^(k * (3 * 2^k)) * gap))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * opBound) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + loss) +
      (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      ((Fintype.card J:ℝ) * B₁)^(k * (3 * 2^k)))
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let height := (precision:ℝ)*(smoothR precision)^c
    ∀ (hnum :
    ((dim : ℝ) * bound₀ + 1)^2 * R + coreBound ≤ budget ∧
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * loss ≤ ε ∧



    Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ∧
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) ∧
    bits ≤ (auxU k precision) ∧ width ≤ 2^(auxU k precision) ∧ log width / log 2 ≤ (auxU k precision) ∧
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ precision ^ e ∧
     0 ≤ family.scale ∧ family.scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2) ∧
    Fintype.card (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ≤ 2^((auxU k precision)^2) ∧
    (precision:ℝ) ≤ scale ∧ (primesOverFinset place (𝓞 F)).card ≤ precision^E₀ ∧ (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
    (hq : (q:ℝ) ≤ scale)
    (hprice : ((bits₀:ℝ) + max (bits₀:ℝ) localM * (((k*(3*2^k):ℕ):ℝ)+1)) * ((bits:ℝ)+2) * (1+((auxU k precision)^100:ℕ)) ≤ 28*scale)
    (fieldCost : ℝ)
    (hf : Real.logb 2 (Module.finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (Module.finrank ℚ F:ℝ) ≤ fieldCost)
    (hprec : Real.logb 2 prime * (1 + (Module.finrank ℚ Base:ℝ) * (fieldCost + 2*q +
      (((auxU k precision)^100:ℕ):ℝ)*(2*bits₀ + (bits:ℝ)*(2*bits₀ + logCost) + 1 + fieldCost))) ≤ scale)
    (hpos : 0 < scale) (hr : 2 ≤ (smoothR precision))
    (hminor : (smoothR precision) ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (fw : Q484.Local.complexBallApproximation F)
    {a b : ℕ} {fieldBound : ℝ} (hm₀ : 0 < precision) (hL : fieldBound ≤ (precision : ℝ))
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ a : ℕ) : ℝ) ^ b)
    (hden : ((2 * (a * b + 1) : ℕ) : ℝ) * Real.logb 2 (precision : ℝ) + q +
      ((auxU k precision)^100:ℕ) * (2 * (bits₀:ℝ) + (bits:ℝ) * (2*bits₀ + ((k*(3*2^k):ℕ):ℝ)*(normalizedLogNorm ideal / Real.log 2))) ≤ scale * (smoothR precision) ^ (β - 1))
    (w₁ : ℕ) (sz : ℝ) (hsz : 1 ≤ sz) (hfk : (Module.finrank ℚ F : ℝ) ≤ 2^sz)
    (hw₁ : width ≤ 2^w₁) (hbt : 3 * (bits : ℝ) + 2 * w₁ ≤ sz)
    (hX : (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^sz)
    (heps : ε ≤ (2:ℝ)^(-(scale * (smoothR precision)^δ)))
    (hcost' : sz + 3 * ((auxU k precision)^100:ℕ) * sz ≤ scale * (smoothR precision)^(β-1))
    (hqpos : 0 < q),
    DyadicEndpointInput prime place k e E₀ L₀ w bound β γ δ c q precision receiving := by

  filter_upwards [dyadicStreamJoinedWord prime place k e E₀ L₀ w bound β γ δ c q paper hk] with a h
  intro precision s N x receiving F L _ _ _ _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ scale hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack budget hC hbudget hd
  intro X Ξ _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ hD hd₀ hc₀ ha₀ pt hp₀ hm₀ slack expand hl raw hR polyL d₀ mass ideal localM
  intro m₂ W m₀ C₀ radius logCost M T bits₀ rank encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hradius hm₁ hk₁ hlen hu₁ ha₁ hc₁
  obtain ⟨hlog,hbound⟩ := streamWordBudget hradius hm₁ hk₁ hlen hu₁ ha₁ hc₁
  exact h receiving (H:=H) (m:=m) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag scale hB hw hw' planar hs hu hsU hwidth pack budget hC hbudget hd
    P raw₀ degree mass₀ local₀ prec₀ D₀ hD hd₀ hc₀ ha₀ pt hp₀ hm₀ slack expand hl raw hR
    (m₂:=m₂) W logCost encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound

#print axioms dyadicStreamJoinedBudget
end Q484.SingleCrystal

