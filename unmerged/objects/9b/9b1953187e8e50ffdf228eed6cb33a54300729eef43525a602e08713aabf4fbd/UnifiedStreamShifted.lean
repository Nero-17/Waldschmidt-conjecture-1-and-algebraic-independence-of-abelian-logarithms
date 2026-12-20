import Q484.SignedDirection.UnifiedStreamGuard
import Q484.SignedDirection.UnifiedGuardShiftedBudget
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
open Q484.SingleCrystal Q484.HeightGrid IsDedekindDomain NumberField
open scoped NumberField
set_option maxHeartbeats 7500000
open Q484.General Q484.Mixed Q484.Crystal Q484.JointCrystal Q484.CrystalFull Q484.TraceNext Q484.HeightFull
private theorem guardPureDirectionMap {k d : ℕ} {ι ι' K β : Type}
    [Field K] [Fintype β] [DecidableEq β] (ix : Fin d ≃ Col ι ι') (τ : K →+* ℂ) :
    (movingDirection β (fun v => pureCoordinates k (Q484.JointCrystal.jetDirection ι ι' K ∘ ix) v)).map τ =
      movingDirection β (fun v => pureCoordinates k (Q484.JointCrystal.jetDirection ι ι' ℂ ∘ ix) v) := by
  rw [movingDirection_map]
  congr 1
  funext v
  unfold pureCoordinates
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases ix (v i) <;> simp [Q484.JointCrystal.jetDirection,Matrix.one_apply,apply_ite τ]
theorem manyStreamGuardShifted {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c : ℕ) (hd : 0 < d) (C₀ A₀ u T : ℝ) (hu : ((k+71:ℕ):ℝ) ≤ u) (ht : max u 1 + 3 ≤ T) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    let β := Fin ⌈X m^3⌉₊
    let J := jetOrder m
    let J₀ := m*⌈smoothR m⌉₊^(k+65)
    ∀ {H n slots : ℕ} [NeZero N] {F K G : Type}
    [Group G] [Fintype G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (U₀ : Fin k → Matrix (Fin d) (Fin d) ℂ) {ι ι' : Type} (ix : Fin d ≃ Col ι ι'),
    let h := fun v => pureCoordinates k (Q484.JointCrystal.jetDirection ι ι' ℂ ∘ ix) v
    ∀
    {κ : Type} [Fintype κ] [DecidableEq κ] (enum : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (slotsEq : Fin slots ≃ Fin k × β × Fin d),
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let σ := P₁ ⊕ (Fin k → β)
    let full := collapsedFull P₁ (Fin k → β)
    let Λ := Multiplicative S
    let W := (P₁ → ZMod N) × ((Fin k × β → JetIndex d J₀) × (Fin (slots-k) → Fin N))
    ∀ (coord : Fin n ≃ ↥full × κ) 
    (row : ((P₁ → ZMod N) × (Fin k × β → JetIndex d J₀ × G)) × JetIndex (fullᶜ).card J ≃ Fin H)
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (χ : Fin k × β → G → G →* Kˣ) (phase : Fin k × β → G → Fin d → ZMod N)
    (ζ : K)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K),
    let raw := fun u => productJet J₀ (a u)
    let coeff := movingDirection β (fun v => pureCoordinates k (Q484.JointCrystal.jetDirection ι ι' K ∘ ix) v)
    let labels := allowedLabels β (↑(S.map (targetEquiv N enum).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let box := RetainedBox full m J
    let I := Subtype labels × ((box × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let v := globalLabelValue S coord
    let H₀ := globalDirectionValue U₀ h enum coord
    let right := jetRight χ phase full J J₀ coeff ζ labels m
    ∀ (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (τ : K →ₐ[ℚ] ℂ) (D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (hq : ∀ a, Function.Bijective (phase a)) (hχ : ∀ a, Function.Injective (χ a))
    (hDM : ∀ a, D₁ a * U₀ a = 1)
    {B₁ : ℝ} (hB' : 1 ≤ B₁) (hM : ∀ a i j, ‖U₀ a i j‖ ≤ B₁)
    (hD : ∀ a i j, ‖D₁ a i j‖ ≤ B₁) (hB₁ : B₁ ≤ (m:ℝ)^A₀)
    (hroot : ζ^N = 1) (hpos : 0 < n),
    let rad := smoothR m
    let ε := (2:ℝ)^(-((m:ℝ)*rad^T))
    ∀ {bad : ℕ} (hb : (bad:ℝ) ≤ C₀*(rad^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hqmul : ∀ r a c, phase r (a*c) = phase r a + phase r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hleft₀ : ∀ r u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (raw u).map τ.toRingHom = frequencyIdeal τ.toRingHom χ phase hq (fun a => U₀ a.1) J₀ r u + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε),
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    ∀ (hU : ((1-corr).rank:ℝ)*rad^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)))
      (Wexp : ℝ) (t₀ : Fin (n*s) × Bool),
    0 ≤ Wexp → Wexp ≤ (m:ℝ)*rad^u → Fintype.card I ≤ 2^(auxU k m/2) →
    let tol := 1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)
    let orb := orbitEquiv full m J Λ
    let active : Fin (n*s) × Bool → Fin n := gridActive
    let pick := fun t => targetGridKey enum coord (active t)
    let rows := multiJointRows box (Fin k × β) G d J₀
    let e := ((Equiv.refl (Subtype labels)).prodCongr rows).trans
      (globalPassiveRow (targetGridLabels enum S β) orb row)
    let left := fun _ : Fin k × β => fun u => raw u * corr
    let Z := rawLetters box (Subtype labels) slotsEq pick left right
    let single := singleLetters box (Subtype labels) left right
    let expand := rawExpansion (m:=m) slotsEq pick t₀
    ∀ {Base L I₁ J₁ Copies Y Block : Type} [Field Base] [NumberField Base]
      [Algebra Base K] [Field L] [Algebra L K] [Algebra L ℂ]
      [Fintype Copies] [DecidableEq Copies] [Fintype Y] [DecidableEq Y]
      [Fintype Block] [DecidableEq Block]
      (place : Ideal (𝓞 Base)) [place.IsMaximal]
      (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial (MarkParam (I₁ ⊕ Option (Col ι ι')) J₁) K)
      (shift : ↥(primesOverFinset place (𝓞 K)) → Equiv.Perm G)
      (except : ↥(primesOverFinset place (𝓞 K)) → BoundedFrequency d m → Finset G)
      (T₁ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (lift : ↥(primesOverFinset place (𝓞 K)) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (Z₀ : SingleAlphabet (Fin k × β) d m → Matrix I I K)
      (hZ : ∀ l, Z₀ l = single l) (cutoff r₁ : ℕ) (B' b' gap : ℝ),
      let dataW := jinDirectionData ix (jinDirectionSlot (ι:=ι) (κ:=ι') I₁ J₁) k K
      let degree := max (cutoff + J₀) ((J + full.card*(m-1))*dataW.degree)
      let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (poly u))
      let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
      let repl := fun v u => Q484.HeightGrid.eraseRows (mask v u) (op v u) * (waveShear (productPerm d J₀ (shift v)) T₁).map
        (MvPolynomial.C : K →+* MvPolynomial (MarkParam (I₁ ⊕ Option (Col ι ι')) J₁) K) + (lift v u).map MvPolynomial.C
      let letters := fun w => modelReplacement labels full m J J₀ (fun _ => repl w) dataW.coeff χ ζ phase
      let polyL := fun w a => ((expand a).map (letters w)).prod
      let places := primesOverFinset place (𝓞 K)
      let size := (auxU k m)^100*((n*s+2)*(k*(3*2^k)*(k*degree)))+1
      (∀ v ∈ places, ∀ (node : MarkParam (I₁ ⊕ Option (Col ι ι')) J₁ → Fin size) (φ : K →ₐ[L] ℂ),
        OrbitFiber (m₂ := m) (fun l => (streamLetters places polyL v l).map
          (MvPolynomial.eval (fun i => ((node i).val : K))))
          φ.toRingHom Prod.mk Y Copies Block (auxU k m) r₁ x
          ((2:ℝ)^((m:ℝ)^(10:ℝ))) B' b' gap) →
      GuardBigDigits (L:=L) (k:=k) (precision:=m) place letters Z₀ degree Wexp r₁ B' b' gap
        τ e f A D Block Y Copies := by
  filter_upwards [manyStreamGuardEnum scale hk d c hd C₀ A₀ u T hu ht] with i ready
  intro m N s x β J J₀ H n slots nz F K G _ _ _ _ _ _ _ U₀ ι ι' ix h κ _ _ enum S slotsEq
  intro P₁ σ full Λ W coord row idx χ phase ζ a corr raw coeff labels box I v H₀ right
  intro f A D hda hA τ D₁ hζ hq hχ hDM B₁ hB' hM hD hB₁ hroot hpos
  intro rad ε bad hb hqmul hχmul hleft hn₀ hm hi hU Wexp t₀ hw hw' hdim
  intro orb active pick rows e left single expand
  intro Base L I₁ J₁ Copies Y Block _ _ _ _ _ _ _ _ _ _ _ _ place _ poly shift except T₁ lift Z₀ hZ cutoff r₁ B' b' gap
  intro dataW degree op mask repl letters polyL places size fiber
  have entries := movingDirectionEntry β
    (fun v => pureCoordinates k (Q484.JointCrystal.jetDirection ι ι' K ∘ ix) v)
    (fun x => x = 0 ∨ x = 1) (.inl rfl) (.inr rfl) (jinPureZeroOne ix)
  refine ready U₀ h enum S slotsEq coord row idx χ phase coeff ζ raw corr f A D hda hA τ D₁
    ?_ hζ hq hχ hDM hB' hM hD hB₁ (c₀:=1) (b₁:=1) zero_le_one ?_ ?_ hroot hpos
    (hB'.trans hB₁) hb hqmul hχmul hleft hn₀ hm hi hU Wexp t₀ hw hw' hdim
    (L:=L) (Y:=Y) (Copies:=Copies) (Block:=Block) place letters Z₀ hZ degree r₁ B' b' gap fiber
  · intro a b
    exact congrFun (congrFun (guardPureDirectionMap (k:=k) (β:=β) ix τ.toRingHom) a) b
  · intro a b
    have hz : coeff a b = 0 ∨ coeff a b = 1 := entries a b
    rcases hz with hz|hz <;> simp [hz]
  · intro ψ a b
    have hz : coeff a b = 0 ∨ coeff a b = 1 := entries a b
    rcases hz with hz|hz <;> simp [hz]
#print axioms manyStreamGuardShifted
end Q484.MovingCompare

