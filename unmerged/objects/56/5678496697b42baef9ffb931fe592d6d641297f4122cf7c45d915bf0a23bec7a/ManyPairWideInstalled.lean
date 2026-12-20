import Q484.JointCrystal.ManyPairLocal
import Q484.SingleCrystal.ChainShiftHeight
import Q484.SingleCrystal.ChainWords
import Q484.SingleCrystal.ChainLocal
import Q484.MovingCompare.OrbitRegisterWindow
import Q484.MovingCompare.OrbitRegisterBasis
import Q484.Upper.RegisterWidth
import Q484.JointCrystal.CurveBoxProduct
import Q484.JointCrystal.CurveBoxEvent
import Q484.Upper.BoxResolvedLocal
import Q484.Upper.OrbitInstance
namespace Q484.JointCrystal
open Q484.PositiveSection
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem manyPairWideInstalled {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ) (hu : u.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    
    {e : Fin (2*n) → Q484.CrystalFull.Letter I}
    {initial : Set ((Fin (2*n) → Q484.CrystalFull.Letter I) → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (Q484.CrystalFull.pairColumn n u v₀)
      initial (2*n) p b (d^(2*n)) r (j r) (q r) (pool r))
    (hk : 2 ≤ (2*n)) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*(d^(2*n))*(2*n)) (ha'₀ : a = 1/(b:ℝ)) (C z : ℝ) (d₀ dBox exponent cc : ℕ)
    (hd₀ : 2 ≤ d₀) (hde : d₀ ≤ exponent+135) (he : 3*(10*z)+4 ≤ ((exponent+135:ℕ):ℝ)) (hz : 2*(((2*n:ℕ):ℝ)+65) ≤ z) (hz' : ((dBox+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (Q484.CrystalFull.pairColumn n u v₀) initial (d^(2*n)) (level b (d^(2*n))) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^(2*n)
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^((2*n)+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((dBox+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin (2*n) => manyBoxBasis h u v₀
      let direction := pureCoordinates (2*n) (manyDirection I ℂ ∘ h)
      let k₃ := (2*n)*(⌈X m^3⌉₊*d)
      let m₁ := d^(2*n)*⌈X m^3⌉₊^(2*n)
      let s := gridS (2*n) m
      ∀ [NeZero N] [Nonempty β] {K K₀ : Type} [Field K₀] [NumberField K₀]
        [Field K] [NumberField K] [Algebra K₀ K] [IsScalarTower ℚ K₀ K]
        [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
        (P₀ : (↥(allSelections (Fin (2*n)) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin (2*n)) (β × Fin d))ᶜ)) (Fin (2*n) → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin (2*n) × β → G)) × (Fin (2*n) × β → JetIndex d J₀))
      let Ξ := (Fin (m₁*s) × Bool) × ((Fin (2*n) → ℤ) ⊕ Finset (Fin (2*n)))
      ∀ [∀ l : ↥P, Fact l.val.Prime] (haux : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (W : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
        (f : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S₀ := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (f l))

      ∀ (σ : (K ≃ₐ[K₀] K) →* CoordinateAut (Fin (2*n) → Q484.CrystalFull.Letter I) N),
      let t := Scales.count b r (j r)
      let y := window b r (j r)
      let event := fun g => complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f
      0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      let P₁ := ↥((fullSelectionIndices (Fin (2*n)) (β × Fin d))ᶜ)
      let W₀ := (P₁ → ZMod N) × (Fin (2*n) × β → JetIndex d J₀)
      let T := Fin (m₁*s) × Bool
      let budget := (m:ℝ)*R^((exponent+135:ℕ):ℝ)
      let δ := (1/2:ℝ)^(⌈precision 0 m D * R ^ ((d₀+1:ℕ):ℝ)⌉₊/8)
      ∀ [Fintype S₀] (τ : K →ₐ[ℚ] ℂ) (ii : K₀) (deg : ℕ)
        (hii : τ (algebraMap K₀ K ii) = Complex.I)
        (hK : Module.finrank ℚ K ≤ m^deg)
        (hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^deg)^(Module.finrank ℚ K))
        {H : ℕ} (idx : ((Fin k₃ → Fin N) × (W₀ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        {W₂ κ : Type} [Fintype W₂] [DecidableEq W₂] [Fintype κ] [DecidableEq κ]
        (col : ((Fin (2*n) → Fin N) × (W₂ × JetIndex (fullᶜ).card J)) ≃ Fin H)
        (hH : 0 < H) (hsize : H*N^m₁ ≤ 2^(auxU (2*n) m/2)) (hX : Fintype.card X₀ = H*N^m₁)
        (hs₀ : 0 < m₁*s)
        {b₀ : ℕ} [Nonempty (sliceData H m₁ N s)] (hb₀ : 0 < b₀) (data : Fin b₀ ≃ sliceData H m₁ N s)
        (row : X₀ ≃ Fin H × (↥full → Fin m × Multiplicative S₀))
        (key : Fin m₁ ↪ (Fin (2*n) → κ))
        (coord : Fin m₁ ≃ ↥full × (Fin (2*n) → Q484.CrystalFull.Letter I))
        (rest : T → W₂ → (Fin (2*n) → κ) → (↥full → Multiplicative S₀) → ℂ × ((P₁ ⊕ (Fin (2*n) → β)) → ℂ))
        (b' : T → W₂ → Fin (2*n) → κ → ℂ)
        (U V : T → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
        {S : Type} {k₂ : ℕ}
        (letter : Ξ → (Fin k₂ → ℤ) ⊕ Finset (Fin k₂)) (sign : Ξ → ℤ)
        (raw : S → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (shift : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (pick : Ξ × (Fin (2*n) × β) → S)
        (coef : ↥(allSelections (Fin (2*n)) (β × Fin d)) → P₁ ⊕ (Fin (2*n) → β) → K)
        (χ : Fin (2*n) × β → G → G →* Kˣ) (ζ : K) (Q : Fin (2*n) × β → G → Fin d → ZMod N),
      let Z := letterBlocks (G := G) P₀ full m J J₀ letter sign (fun p => raw (pick p)) coef χ ζ Q
      let v := fun (r : ↥full) (g : Multiplicative S₀) (p : Fin m₁) =>
        if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
      let H₀ := fun (r : ↥full) (p : Fin m₁) =>
        if (coord p).1 = r then Q484.CrystalFull.pairColumn n u v₀ (coord p).2 else 0
      let e₁ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S₀)) W₂) col
      let lhs := fun t => passiveTransport row e₁ (U t)
      let rhs := fun t => passiveTransport e₁ row (V t)
      let phase := fun t : T => coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b' t) (key (gridActive t))
      let principal := fun t l => lhs t * selectionAlphabet N Finset.univ (phase t)
        (spectatorAction W₂ (labelAction full m J)) l * rhs t
      (∀ l mask, letter l = Sum.inr mask → sign l = 1 ∨ sign l = -1) →
      (∀ i j, ((1 : ℕ) : K) * coef i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (coef i j)‖ ≤ 1) →
      (∀ p, Function.Injective (χ p)) → ζ ^ N = 1 →
      ((1-shift).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G) * (2*(cc:ℝ)) →
      let shifted := fun t : Option S => Option.elim t 1 raw * shift
      Q484.Local.jointEnvelope (fun z => ∃ t i j, shifted t i j = z)
        ((m:ℝ)*R^(exponent+101)*Real.log 2) →
      (∀ (ψ : K →+* ℂ) t i j, ‖ψ (shifted t i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(exponent+101))) →
      Q484.PositiveSection.physicalOutput X₀ T (2*n) K m d₀ R δ τ.toRingHom (fun t l => Z (t,l)) principal →
      (∀ g, event g →
        let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
        BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
          (Equiv.arrowCongr (Equiv.refl (Fin (2*n))) h) Sg P₀ (orbitEmbedding τ g).toRingHom
          M direction side ⌈R⌉₊ tol Z Wmax) →
      Nonempty (OrbitStream event (auxU (2*n) m) m deg budget R (precision a m D)) := by
  have scale := curveBoxScales hb hs
  have ha₁ : (2*n)+180 ≤ exponent+130 := by
    push_cast at he
    exact_mod_cast (show ((2*n:ℕ):ℝ)+180 ≤ (exponent:ℝ)+130 by linarith)
  filter_upwards [curveLetterMix scale (by omega : 0 < (2*n)) (exponent+130) cc d ha₁, manyPairLocal h u v₀ hu hv hb hs hk ha hchoose ha'₀ C z
      ((exponent+135:ℕ):ℝ) (8*(cc:ℝ)) dBox (by positivity) he hz hz',
    eventual_orbit_register_window scale hk d cc exponent hd₀ hde ha,
    node_matrix scale (by omega : 0 < (2*n)), full_scale scale (2*n),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (((2*n) * (3 * 2^(2*n)) : ℕ):ℝ)),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (scale.U_R (2*n) 1 (show (0:ℝ) < 1 by norm_num)).def zero_lt_one] with r mix loc win hm hf hr hr₄ hlen₀ hm₀ hu₀
  intro F P m D N R β J J₀ side Wmax tol M direction k₃ m₁ s nz ne K K₀ _ _ _ _ _ _ _ _ _ P₀ _ _
  intro G full X₀ Ξ primes haux hd W hc f S₀ σ t y event ht hy hl
  intro P₁ W₀ T budget δ fs τ ii deg hii hK hdisc H idx W₂ κ _ _ _ _ col hH hsize hX hs₀ b₀ _ hb₀ data
  intro row key coord rest b' U V huv hvu S k₂ letter sign raw shift pick coef χ ζ Q Z
  intro v H₀ e₁ lhs rhs phase principal hsign hcoef harch hχ hζ hshift shifted henv hinf phys models
  have hu₁ : (auxU (2*n) m:ℝ) ≤ R := by
    have hauxU : (auxU (2*n) m:ℝ) ≤ |R| := by
      simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul] using hu₀
    rwa [abs_of_nonneg (show 0 ≤ R from zero_le_one.trans hr)] at hauxU
  have hx₁ : 0 < Fintype.card X₀ := by rw [hX]; exact Nat.mul_pos hH (pow_pos (NeZero.pos N) _)
  letI : NeZero (2*n) := ⟨by omega⟩
  have hdim₁ : Fintype.card (JetIndex d J₀ × G) ≤ 2^(auxU (2*n) m/2) :=
    (curveShiftDimension (T := Fin (2*n) × β) (G := G) (J := JetIndex d J₀)
      (A := Subtype P₀) (B := RetainedBox full m J) hx₁).trans (hX.trans_le hsize)
  have hraw := @curveShiftHeight K _ _ _ _ _ _ m (auxU (2*n) m/2) exponent ((2*n)*(3*2^(2*n))) R
    hm₀ hr₄ ((Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans hu₁) hlen₀ hdim₁ shifted henv hinf
  have hg : Fintype.card G ≤ m^((2*n)*d) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)),
      Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have mixed := mix (G := G) hg (K := K) (Ξ := Ξ) (S := S) (k₂ := k₂)
    P₀ full letter sign raw shift pick coef χ ζ Q hsign hcoef harch hχ hζ
    (hX.trans_le hsize) hshift @hraw
  have words : ∃ corr : Matrix X₀ X₀ K,
        ((1-corr).rank:ℝ) * R^29 ≤ Fintype.card X₀ * (8 * (cc:ℝ)) ∧
        ∀ {n' l' : ℕ} (x' : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
          (∀ t z, (digits t z).length ≤ (2*n) * (3 * 2^(2*n))) →
          Nonempty (WordSize (n := n') (l := l') x' (fun a => Z a * corr) digits budget ((2:ℝ)^budget)) :=
    ⟨_,mixed.1,mixed.2⟩
  obtain ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,res⟩ := loc
  let enum : Fin (d^(2*n)) ≃ (Fin (2*n) → Q484.CrystalFull.Letter I) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, ← Fintype.card_congr h, Fintype.card_fin, Fintype.card_fin])).symm
  obtain ⟨hi,hnp,hbnd,run⟩ := res enum (K := K) (K₀ := K₀) P₀ haux hd W hc f
  have hcard : Fintype.card ↥full ≤ auxU (2*n) m := by
    simpa only [full, collapsedFull, Fintype.card_coe, Finset.card_map, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, β] using hf.2.1
  change 1 ≤ R at hr
  have hbnd' : Real.exp ((((2*n:ℕ):ℝ)+6)*m*Real.log m) ^ Fintype.card ↥full ≤ (2:ℝ)^((m:ℝ)*R^(d₀-1)) :=
    (hm _ hcard).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : 1 ≤ d₀-1)) (Nat.cast_nonneg m)))
  obtain ⟨inv,hda,_,ha₀,hd₁,hforward⟩ := joint_grid_input S₀ (Q484.CrystalFull.pairColumn n u v₀) hbnd coord.toEmbedding
  have hdim : m₁ = d^(2*n)*full.card := by
    simp only [m₁,full,collapsedFull,Finset.card_map,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,β]
  have hlabel := index_card_multiplicative S₀ m hi
  rw [Fintype.card_congr (Multiplicative.toAdd :
    Multiplicative ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod N) ≃ ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod N)),
    Fintype.card_fun,ZMod.card, ← Fintype.card_congr enum,Fintype.card_fin] at hlabel
  have hx := hx₁
  refine win (n := m₁) (J := J) (H := H) (I := X₀) (κ := κ) (Λ := Multiplicative S₀)
    (F := ↥full → Multiplicative ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod N)) (K := K)
    W₂ full col row key v H₀ rest b' (jointFrequency coord.toEmbedding) _ inv hda hforward U V huv hvu
    τ Z (fun t l => (t,l)) (hX.trans_le hsize) hdim hlabel.symm hx words phys event ii _ deg b₀
    data hii ha₀ hd₁ hbnd' hs₀ hK hdisc ?_
  intro corr hcorr digits hlen hm' j₁
  have hev := (Finset.mem_filter.mp j₁.property).2.2
  have local₀ := (run σ j₁.val ht hy hl hev).2.2.2
  exact local₀ (⟨0,hs₀⟩,false) τ Z (models j₁.val hev) corr hcorr idx col
    (registerWidth idx col hH) hH hsize hX hb₀ data digits hlen hm'
#print axioms manyPairWideInstalled
end Q484.JointCrystal


