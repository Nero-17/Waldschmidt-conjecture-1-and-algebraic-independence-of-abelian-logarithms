import Q484.QuantFull.AlignedLetters
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
variable {I₁ T₂ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂] [Nonempty (I₁ ⊕ T₂)]


open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false
open Q484.Readout
def PhysicalSourceRows {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K]
    (k d m : ℕ) (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (θ D K₀ C₀ u T C : ℝ)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (m^k)) →+ V)
    (hi : Function.Injective label)
    (ho : ∀ y, m^k • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (m^k • Q) =
       m^k • Q) : Prop :=
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    ∀ target : Prop, (∀ [NeZero N] [Nonempty β]
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (rows : BoundedFrequency d m → FullGrid (I₁ ⊕ T₂) N → (Fin d → ℕ) → K),
    let W := FullGrid (I₁ ⊕ T₂) N
    let Y₀ := JetIndex d J₀ × W
    let Z₀ := fun u => productJet J₀ (rows u)
    ∀ (proj : Matrix Y₀ Y₀ K)
    (bad : BoundedFrequency d m → Finset (FullGrid (I₁ ⊕ T₂) N))
    (deleted : ℕ) (hbad : ((deleted+(1-proj).rank:ℕ):ℝ) ≤ C*(R^30)⁻¹*Fintype.card Y₀)
    (hcount : ∀ w, Fintype.card (JetIndex d J₀) * (bad w).card ≤ deleted)
    (hrow : ∀ w, ∀ y ∉ bad w, ∀ j, (∑ i, j i) < J₀ →
      ‖σ₀ (rows w y j) - mixedMode ιe ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ w y j‖ ≤
        (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ w i j, (Z₀ w * proj) i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ w (τ : K →+* ℂ) i j, ‖τ ((Z₀ w * proj) i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*D^((1+θ)*exponent d k)
    ∀ (ℓ a a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊ ^ 40 ≤ N)
    (hrank : (1-proj).rank * ⌊R⌋₊^31 ≤ a₁ * Fintype.card Y₀)
    (hK : K₀ = (2:ℝ)^30*a + 2^30*a₁),
    let Rₛ := ⌊R⌋₊
    let Pₛ := scale
    (3 * (ℓ * Rₛ ^ 40) : ℕ) ≤ Pₛ*(R)^C₀ →
    ℓ ≤ m^2 → 2*d+2 ≤ a →
    (∀ gal₀ : K ≃ₐ[L] K, gal₀ ≠ 1 → ∀ w,
      RawOrbit ιe label hi ho Q hf J₀ m ℓ Rₛ gal₀ (orbitEmbedding σ₀ gal₀).toRingHom
        ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ (rows w)
        ((2:ℝ)^(-(Pₛ*R^(2:ℝ)))) (2^(Pₛ*R^C₀))) →
    target) → target

theorem physicalSource {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K]
    (k d m : ℕ) [NeZero (m^k)] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (θ D K₀ C₀ u T C : ℝ)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    {V : Type} [AddCommGroup V] [DistribMulAction (K ≃ₐ[L] K) V]
    (label : (I₁ ⊕ T₂ → ZMod (m^k)) →+ V)
    (hi : Function.Injective label)
    (ho : ∀ y, m^k • y = 0 → ∃ x, label x = y)
    (Q : V) (hf : ∀ gal₀ : K ≃ₐ[L] K, gal₀ • (m^k • Q) =
       m^k • Q)
    (hg : ∀ gal₀, g gal₀ = reindexUnit ιe (globalLetter label hi ho Q hf gal₀))
    (hτ : τ ≠ 0) (hU : U₀.det ≠ 0)
    (data : PhysicalSourceRows k d m ιe θ D K₀ C₀ u T C τ U₀ v₁ σ₀ ζ label hi ho Q hf) :
    CommonSource (k:=k) (d:=d) (m:=m) (F:=K) L θ D K₀ C₀ u T C g
      ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ := by
  unfold PhysicalSourceRows at data
  refine data _ ?_
  intro nz nb hζ hroot rows W Y₀ Z₀ proj bad deleted hbad hcount hrow hjoint hsize
    scale ℓ a a₁ hl hs hn hrank hK Rₛ Pₛ hside hm hd boxes
  let N := m ^ k
  let β := Fin ⌈X m^3⌉₊
  let J₀ := jetOrder m
  let U := fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix ιe ιe)ᵀ
  let G := Multiplicative (Fin d → ZMod N)
  let ix := Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) (mixedOrder ιe N)
  let I := JetIndex d J₀ × G
  have card : Fintype.card I = Fintype.card Y₀ := Fintype.card_congr ix
  have rank : (1-proj.submatrix ix ix).rank = (1-proj).rank := by
    have eq : 1 - proj.submatrix ix ix = (1-proj).submatrix ix ix := by
      apply Matrix.ext
      intro i j
      simp [Matrix.one_apply]
    rw [eq, Matrix.rank_submatrix]
  have mul (w : BoundedFrequency d m) : (Z₀ w).submatrix ix ix * proj.submatrix ix ix =
      (Z₀ w * proj).submatrix ix ix := by rw [Matrix.submatrix_mul_equiv]
  obtain ⟨V₀,B,hVM,_⟩ := movingInverse ιe hτ hU v₁
  obtain ⟨den,hne,hlog,hden⟩ := hjoint.ideal
  intro target build
  refine build σ₀ ζ hζ hroot (fun _ w => (Z₀ w).submatrix ix ix) (proj.submatrix ix ix) deleted
    ?_ ?_ den hne hlog ?_ ?_ ℓ a a₁ hl hs hn ?_ hK hside ?_
  · rw [rank]
    change _ ≤ _ * (Fintype.card I : ℝ)
    rw [card]
    exact hbad
  · exact mixedLeftRows (k:=k) (β:=β) ιe _ σ₀.toRingHom ζ hζ rows bad (by positivity) hcount hrow
  · intro r w i j
    rw [mul]
    exact hden _ ⟨w,ix i,ix j,rfl⟩
  · intro r w ψ i j
    rw [mul]
    exact hsize w ψ (ix i) (ix j)
  · rw [rank,card]
    exact hrank
  intro gal₀ hne ψ r₁ w basis
  obtain ⟨inv,err,block,Z,h1,h2,h3,h4,h5,h6⟩ :=
    rawOrbitBox ιe label hi ho Q hf gal₀ ψ (U r₁.1) V₀ hVM hl (Nat.floor_pos.mpr hs) hn hm
      (rows w) _ _ (boxes gal₀ hne w)
  unfold basis
  rw [hg]
  exact ⟨inv,err,block,Z,h1,h2,h3,h4.trans (Nat.mul_le_mul_right _ hd),h5,h6⟩

#print axioms physicalSource
end Q484.QuantTheta
