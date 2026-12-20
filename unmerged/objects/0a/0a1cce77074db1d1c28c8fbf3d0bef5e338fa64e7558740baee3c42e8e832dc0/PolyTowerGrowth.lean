import Q484.QuantFull.PolyScalarGrowth
import Q484.QuantFull.PolyFinalGrowth
import Q484.PositiveSection.LetterAbsorb
namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Q484.Smooth Q484.Local Filter
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem polyTowerGrowth (ρ T : Type) [Fintype ρ] [Fintype T]
    {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (dim d n d₀ w b b' p s : ℕ) (hp : 0 < p)
    {HZ HZ' δ : ℝ} (hHZ : 0 ≤ HZ) (hHZ' : 0 ≤ HZ') (hδ : 0 < δ) (Hrec : ℝ) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    ∀ P : ℝ, (m j:ℝ) ≤ P → P ≤ (m j:ℝ)^2 →
    ∀ (N bits : ℕ) (B₀ B₁ x : ℝ), 0 < N → Real.log (N:ℝ) ≤ R^2 →
    (bits:ℝ) ≤ (m j:ℝ)*R^(d₀+3) → B₀ ≤ R^w → B₁ ≤ R^w → x ≤ (m j:ℝ)*R^w →
    ∀ b₀ : ℕ, 6*(d₀+w+50)+131 ≤ b₀ →
    let J := jetOrder (m j)
    let cut := ⌈42*P⌉₊
    let r := ⌊(m j:ℝ)*R^(d₀+3)⌋₊
    let Hq := 2*((m j:ℝ)*R^(d₀+3))
    let M := (2:ℝ)^bits
    let G := max 1 Hrec
    let aa := polyGridBits (mixedGridArchBound ρ dim d cut J r b Hq HZ B₀)
    let D₁ := 2 * (cut + J) + cut
    let B := (Fintype.card T : ℝ) * (m j)
    let bound := (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^Fintype.card (Fin n ⊕ T) *
        ((((cut : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (((cut : ℝ)+1) * (max 1 B)^cut)) *
          (2 ^ Fintype.card (Fin n ⊕ T) * max 1 B)^J))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)))
    let loss := Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))
    let height := mixedGridWordCost ρ dim d cut J r b Hq HZ B₀ +
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m j : ℝ))) + loss + H₂ + loss
    let size₀ := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * ((2:ℝ)^aa*(max 1 (m j:ℝ))^J))
    let size := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (size₀*bound))
    let HP := 2 * zeroDiscHeight ρ dim d cut J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d (cut+J) r b' Hq HZ') +
      B₁ * ((cut+J+(r+(cut+J)*b') : ℕ) : ℝ) + Real.log (J.factorial : ℝ)
    let H := max 0 height
    let aMax := polyGridBits size
    let Braw := polyGridBits (M * G ^ r / δ ^ (cut+J))
    let BP := polyGridBits ((2:ℝ)^Braw * (p:ℝ)^J)
    let BQ := polyGridBits ((p:ℝ)^(cut+J+J))
    let Hbudget := HP / Real.log 2 + BP + (H₂ / Real.log 2 + BQ) + aMax
    let sample := ⌈R^31⌉₊^2
    let L := ⌈(x + sample * H) / Real.log 2⌉₊
    let A := (2*(s:ℝ)+2)*((sample:ℝ)+s+1)
    ((L:ℝ)+Hbudget+s*(sample:ℝ)^2+A)*Real.log 2 ≤ P*R^(b₀-1) ∧
    max (L:ℝ) (BP+BQ+s*(sample:ℝ)^2) ≤ P*R^(b₀-1) ∧
    aMax+A ≤ P*R^(b₀-1) := by
  let a := d₀+w+50
  let I := Unit ⊕ (Option (Fin dim) × ρ)
  let V := Fin dim ⊕ (Fin dim × Fin dim)
  let t := Fintype.card (Fin n ⊕ T)
  let U := fun k : ℕ => Real.log (((Fintype.card I:ℝ)+1)*((k:ℝ)+1)^Fintype.card I)
  have ht := smooth_top.comp scale.m_top
  have ev (c : ℝ) : ∀ᶠ j in atTop, c ≤ smoothR (m j) := ht.eventually (eventually_ge_atTop c)
  filter_upwards [scale.m_top.eventually letterLogSmooth, scale.jet_order,
    scale.m_top.eventually (eventually_ge_atTop 1), ev 300, ev b,ev b',ev HZ,ev HZ',
    ev (Fintype.card I),ev (Fintype.card V),ev (2*(dim:ℝ)+3),ev d,
    ev (Real.log ((d:ℝ)+1)),ev (U b),ev (U b'),ev t,ev (Fintype.card T),
    ev (Real.log (2*((1:ℝ)+1)^t)),ev (Real.log (p:ℝ)),ev (Real.log (max 1 Hrec)),
    ev (-Real.log δ),polyFinalGrowth scale ((6*a:ℕ):ℝ) s]
    with j hlog hj hm hr hb hb' hz hz' hc hc' hdim hdim' hd hu hu' ht₁ ht₂ ht₃ hpl hgl hdl hf
  intro R P hP hP' N bits B₀ B₁ x hN hn hbits hB hB' hx b₀ hb₀ J cut r Hq M G aa D₁ B
    bound H₂ loss height size₀ size HP H aMax Braw BP BQ Hbudget sample L A
  let S := R^a
  let Z := P*S
  let X := P*S^3
  have hr₁ : 1 ≤ R := by change 300 ≤ R at hr; linarith
  have hm₁ : 1 ≤ (m j:ℝ) := by exact_mod_cast hm
  have hp₁ := hm₁.trans hP
  have hp₀ := zero_lt_one.trans_le hp₁
  have hRS : R ≤ S := le_self_pow₀ hr₁ (by unfold a; omega)
  have hS : 300 ≤ S := hr.trans hRS
  have hs := hr₁.trans hRS
  have hs₀ := zero_lt_one.trans_le hs
  have hS₂ : S ≤ S^2 := by nlinarith
  have hS₃ : S ≤ S^3 := le_self_pow₀ hs (by decide)
  have hSX : S ≤ X := hS₃.trans (le_mul_of_one_le_left (by positivity) hp₁)
  have hX := hs.trans hSX
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hp₁ hs
  have hPZ : P ≤ Z := le_mul_of_one_le_right hp₀.le hs
  have hZX : Z ≤ X := mul_le_mul_of_nonneg_left hS₃ hp₀.le
  have hl : Real.log X ≤ S^2 := by
    unfold X
    rw [Real.log_mul hp₀.ne' (by positivity), Real.log_pow]
    have h := Real.log_le_log hp₀ hP'
    rw [Real.log_pow] at h
    norm_num at h ⊢
    nlinarith only [h,hlog.trans hRS,Real.log_le_sub_one_of_pos hs₀,hS]
  have power (k : ℕ) (hk : k ≤ a) : (m j:ℝ)*R^k ≤ Z :=
    mul_le_mul hP (pow_le_pow_right₀ hr₁ hk) (by positivity) hp₀.le
  have hmass := power (d₀+3) (by unfold a; omega)
  have hrz : (r:ℝ) ≤ Z := (Nat.floor_le (by positivity : 0 ≤ (m j:ℝ)*R^(d₀+3))).trans hmass
  have hjz : (J:ℝ) ≤ 2*Z := by
    refine hj.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (power 40 (by unfold a; omega)) (by norm_num)
  have hcz : (cut:ℝ) ≤ 43*Z := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 42*P)).le.trans ?_
    linarith only [hPZ,hZ]
  have hlarge : 300*Z ≤ X := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (hS.trans hS₂) (zero_le_one.trans hZ)).trans_eq ?_
    unfold X Z; ring
  have hdeg (k : ℕ) (hk : (k:ℝ) ≤ R) : ((cut+J+(r+(cut+J)*k):ℕ):ℝ)+1 ≤ X := by
    push_cast
    have hm₀ := mul_le_mul (show (cut:ℝ)+J ≤ 45*Z by linarith only [hcz,hjz])
      (hk.trans hRS) (Nat.cast_nonneg _) (by positivity)
    have hlarge' : 300*(Z*S) ≤ X := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ Z*S)).trans_eq ?_
      unfold X Z; ring
    have hz₁ : Z ≤ Z*S := le_mul_of_one_le_right (by positivity) hs
    linarith only [hlarge',hm₀,hz₁,hcz,hjz,hrz,hZ]
  have hd₀ := hdeg b hb
  have hd₁ := hdeg b' hb'
  have hRX := hRS.trans hSX
  have hq : 0 ≤ Hq := by unfold Hq; positivity
  have hq' : Hq ≤ 2*X := mul_le_mul_of_nonneg_left (hmass.trans hZX) (by norm_num)
  have hw := polyDiscGrowth ρ dim d cut J r b Hq HZ X S hs hX hl hd₀ hq hq' hHZ
    (hz.trans hRS) (hc.trans hRX) (hd.trans hRS) (hu.trans hRS) (hdim.trans hRX) (hdim'.trans hRX)
  have hw' := polyDiscGrowth ρ dim d cut J r b' Hq HZ' X S hs hX hl hd₁ hq hq' hHZ'
    (hz'.trans hRS) (hc.trans hRX) (hd.trans hRS) (hu'.trans hRS) (hdim.trans hRX) (hdim'.trans hRX)
  have hws : R^w ≤ S := pow_le_pow_right₀ hr₁ (by unfold a; omega)
  have hbnd : (Fintype.card T:ℝ)*m j ≤ X := by
    rw [mul_comm]
    exact (mul_le_mul hP (ht₂.trans hRS) (Nat.cast_nonneg _) hp₀.le).trans hZX
  obtain ⟨h₁,h₂,h₃,h₄⟩ := polyScalarGrowth ρ T dim d n b b' p (m j) cut J r N bits X S Hq HZ HZ' B₀ B₁ G δ
    hX hs hl (by linarith only [hjz,hZ,hlarge]) (by linarith only [hcz,hZ,hlarge])
    (by push_cast; linarith only [hjz,hcz,hZ,hlarge]) (ht₁.trans hRX) (hdim'.trans hRX)
    (hP.trans (hPZ.trans hZX)) hN (hn.trans (pow_le_pow_right₀ hr₁ (by unfold a; omega)))
    hbnd (ht₃.trans hRS) hp (hpl.trans hRS) (le_max_left _ _) (hgl.trans hRS) hδ (hdl.trans hRS)
    (hbits.trans (hmass.trans hZX)) (hrz.trans hZX) (by push_cast; linarith only [hcz,hjz,hZ,hlarge])
    (hB.trans hws) (hB'.trans hws) (hc.trans hRX) (hc'.trans hRX) hd₀ hd₁ hw hw'
  have hbig : 300*(X*S^2) ≤ P*R^((6*a:ℕ):ℝ) := by
    rw [Real.rpow_natCast, Nat.mul_comm 6 a, pow_mul]
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ X*S^2)).trans_eq ?_
    unfold X S; ring
  have hy : 0 ≤ X*S^2 := by positivity
  have hxx : x ≤ P*R^((6*a:ℕ):ℝ) := by
    refine (hx.trans (power w (by unfold a; omega))).trans (hZX.trans ?_)
    exact (le_mul_of_one_le_right (zero_le_one.trans hX) (hs.trans hS₂)).trans
      ((le_mul_of_one_le_left hy (by norm_num : (1:ℝ) ≤ 300)).trans hbig)
  have hbu : ((⌈((6*a:ℕ):ℝ)⌉₊+130:ℕ):ℝ) ≤ ((b₀-1:ℕ):ℝ) := by
    rw [Nat.ceil_natCast]
    exact Nat.cast_le.mpr (by unfold a; omega)
  obtain ⟨hc₀,hc₁,hc₂⟩ := hf P hp₁ x H Hbudget (BP+BQ) aMax hxx
    (h₁.trans (by linarith only [hy,hbig])) (h₂.trans hbig)
    (h₃.trans (by linarith only [hy,hbig])) (h₄.trans (by linarith only [hy,hbig])) _ hbu
  rw [Real.rpow_natCast] at hc₀ hc₁ hc₂
  exact ⟨hc₀.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])),hc₁,hc₂⟩

#print axioms polyTowerGrowth
end Q484.QuantTheta
