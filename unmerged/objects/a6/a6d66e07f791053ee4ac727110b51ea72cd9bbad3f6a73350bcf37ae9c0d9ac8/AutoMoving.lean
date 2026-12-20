import Q484.MixedFull.ArbitraryMoving
import Q484.CompareFull.AutoFrequency
import Q484.CompareFull.AutoCharacter
import Q484.CompareFull.AutoOrigin
namespace Q484.CompareFull
open Q484.Mixed
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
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
section
variable {d : ℕ} {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]

variable {k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

def AutoOrbit (σ₀ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[L] F)
    (D : ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (Cell : Type) (cell : R₀ → I₀ → Cell) (L : ℕ),
    (∀ t, V t * M t = 1) ∧

    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (0 < L) ∧
    (∀ r x y, cell r x = cell r y → ∀ j,
      (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) x j -
       Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) y j).natAbs ≤ L) ∧
    let P := (m:ℝ)*D^(2*exponent d k)
    (L : ℝ) ≤ P*(smoothR m)^C ∧
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map (orbitEmbedding σ₀ γ).toRingHom - err) * basis = B + Z ∧
      (∀ x y, cell r x ≠ cell r y → B x y = 0) ∧
      (Z.rank : ℝ) ≤ K*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C))
end
theorem autoMoving {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (e₁ : ℕ) {L : Type} [Field L] [NumberField L]
    (e : Fin d → L) (imag : L) (himag : imag^2 = -1)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (hpower : 1 ≤ power) (K₀ C₀ : ℝ)
    (η : ℝ) (hη : 0 < η) (hC₀ : 0 ≤ C₀)
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {K : Type}
    [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K]
    [Fintype (K ≃ₐ[L] K)] (σ₀ : K →ₐ[ℚ] ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (hindex : S.index = m)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (hsampled : sampledBounds (globalFullTransform U (fun i => σ₀ (autoTensor K k e i))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = autoFrequency N U J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u))
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (m:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (direction : Fin d → ℂ)
    (act : ∀ a, (U a).transpose.mulVec (fun j => σ₀ (algebraMap L K (e j))) = direction),
    (∀ γ : K ≃ₐ[L] K, γ ≠ 1 →
      AutoOrbit (m := m) σ₀ γ (D i) power K₀ C₀ (g γ) left U) →
    ((Finset.univ.filter (fun γ : K ≃ₐ[L] K =>
      γ ≠ 1 ∧ moving (m := M i) S g direction (D i) η γ)).card : ℝ) <
        D i ^ (-exponent d k) * (Module.finrank ℚ K : ℝ) := by

  obtain ⟨c₀,b,hc,hb,bounds⟩ := autoOrigin k e
  let c : ℝ := ((2*(k+65):ℕ):ℝ)
  let z := max (u+3) (10*c)
  have huz : u+3 ≤ z := le_max_left _ _
  have hz : 41 ≤ z := by linarith
  filter_upwards [arbitraryMoving hm hd hr hl hk hdim e₁ z targets data ext flux seed power
    (2*(2*(z+1)+1)) c K₀ C₀ η hη hz le_rfl le_rfl (le_max_right _ _) hC₀ a u T
    (max A 1) C hT hu huz hc, hm.eventually (eventually_ge_atTop ⌈b⌉₊)] with i est hlim
  intro m N β R J₀ slots G nz nb K _ _ _ _ _ σ₀ S hindex U V hDM hsampled ζ hζ hroot
    B hB hB' hU hV left bad hbad hleft den hne hlog hden hsize hfield fw g direction act boxes
  obtain ⟨char,hinjChar,hmul,hval,⟨idx⟩⟩ := autoCharacter k ⌈X m^3⌉₊ d σ₀ ζ hζ hroot
  obtain ⟨hdv,hall⟩ := bounds K
  have hbm : b ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlim)
  have hm' := hb.trans hbm
  have hbig : b ≤ (m:ℝ)^max A 1 := hbm.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm' (le_max_right A 1))
  refine est σ₀ imag himag S hindex char hinjChar hmul idx U V hDM (autoTensor K k e)
    hsampled ζ hζ hroot hval hB (hB'.trans (Real.rpow_le_rpow_of_exponent_le hm' (le_max_left _ _)))
    hb hbig hU hV hdv hall left hbad ?_ den hne hlog hden hsize hfield fw g direction ?_
  · intro r w
    rw [frequencyIdeal_eq_auto σ₀ ζ hζ char hval U J₀ r w]
    exact hleft r w
  · intro γ hγ
    exact autoOriginOrbit (m := m) e σ₀ γ (D i) _ power K₀ C₀ (g γ) direction left U act hall
      (hbm.trans (le_self_pow₀ hm' hpower)) (boxes γ hγ)
#print axioms autoMoving
end Q484.CompareFull
