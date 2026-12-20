import Q484.JointCrystal.PureManyFrameModel
import Q484.SingleCrystal.ChainWideDyadicOutput

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal

theorem hpPureManyWideDyadicFrame (I K : Type) [Fintype I] (J₀ : I → Type) [∀ i, Fintype (J₀ i)]
    [Field K]
    (d k p w v c : ℕ) (hk : 2 ≤ k) (hw : k+66 ≤ w) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F] (τ : F →+* ℂ) (ζ : F)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (imag : K)
    (E₀ : I → EllipticChart J₀)
    (Z₀ : FrameForms J₀ d) (a : Fin d → Frame J₀ K)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ l, Z₀.x (symbolDirections M₁ l) = τ (algebraMap K F (a l).scalar))
    (hz' : ∀ i l, Z₀.z i (symbolDirections M₁ l) = τ (algebraMap K F ((a l).z i)))
    (ht : ∀ i l, Z₀.t i (symbolDirections M₁ l) = τ (algebraMap K F ((a l).t i)))
    (hg : ∀ i j l, Z₀.γ i j (symbolDirections M₁ l) =
      τ (algebraMap K F ((a l).alpha i j)) - (E₀ i).ζ ((E₀ i).q i j) * τ (algebraMap K F ((a l).z i)) +
        (E₀ i).q i j * τ (algebraMap K F ((a l).t i)))
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (h₂ : ∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j))
    (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (q : (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m →
      MvPolynomial (Unit × P J₀) K)
    (bad : Finset (Multiplicative (Fin d → ZMod (m^k))))
    {D bitsQ : ℕ} {Ω : Set (Fin d → ℝ)}
    {η ρ δ A B C ε V T Cdel pack C₀ : ℝ} (X₀ : Set (Fin d → ℂ)),
    let R := smoothR m
    let J := (wideJet k m)
    let Z := Z₀
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW g₂ Y (a i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    let b := Z.manyChart E₀
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x ∉ bad, ∀ z ∈ Metric.closedBall
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀) →
    (∀ x, ok x → GridManyValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (0 ≤ A) → (∀ u, (q u).totalDegree ≤ D) →
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) →
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) →
    (D:ℝ) ≤ (m:ℝ)*R^w → A + bitsQ * Real.log 2 ≤ (m:ℝ)*R^w →
    1 ≤ B → B ≤ (m:ℝ)^p → 1 ≤ C → C ≤ (m:ℝ)^p →
    (R^v)⁻¹ ≤ ρ → (R^v)⁻¹ ≤ η →
    generatorBalls b Ω η ρ B → (0 < δ) →
    (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) →
    (2 * Real.pi ≤ C) →
    (∀ r i, (∑ j, ‖symbolDirections (M r) i j‖) * (2 * Real.pi) ≤ C) →
    (Fintype.card (JetIndex d J) * bad.card ≤ hpDeleted d (m^k) J R) →
    (bad.card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k)))) →
    (∀ x ∉ bad, ok x) →
    (∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) →
    (1 ≤ V) → (∀ r i, (J : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
    (ε * V^J ≤ (2:ℝ)^(-((m:ℝ)*R^T))) →
    (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (τ.comp (algebraMap K F)) (q u)) -
      Complex.exp (sourceModeLinear u.2 x)‖ ≤ ε) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
  filter_upwards [hpWidePointScale d k p (Fintype.card (Unit × P J₀)) w v hk hw,
    smooth_top.eventually (eventually_ge_atTop 1)] with m scale hr
  intro _ F _ _ τ ζ hζ imag E₀ Z₀ a M₁ hx hz' ht hg g₂ Y h₂ hY ok values q bad D bitsQ Ω η ρ δ A B C ε V T Cdel
    pack C₀ X₀ R J Z M W point b hm hsize hC₀ hdel hX hval hA hD hdy ha hd hheight
    hb hB hc hC hρ hη hz hδ hu hπ hdir hbad hcard hgood hdist hV hv herr hsmall
  have hr1 : 1 ≤ R := hr
  have hrp : 0 < R := zero_lt_one.trans_le hr1
  have hpack := mul_le_mul_of_nonneg_right hm (pow_nonneg hrp.le w)
  have he : A ≤ pack*R^w := (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg bitsQ) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans
      (hheight.trans hpack)
  obtain ⟨hl,hlm,hln,hface,hmass,hcut,cost,hbits,hlocal,hlocalmass⟩ :=
    scale hm hsize hC₀ (hd.trans hpack) he hb hB hc hC hρ hη
  let ℓ := ⌈pack*R^w*(R^2)^4*R^v⌉₊
  let deleted := hpDeleted d (m^k) J R
  refine ⟨q,D,bitsQ,A,deleted,ℓ,rfl,hA,hD,hdy,ha,hd,hheight,
    hp_deleted_reserve d (m^k) J c hr1 hdel,hlm,hl,hr1,hln,hface,?_⟩
  exact hpPureManyFrameModel (J := J) (ℓ := ℓ) (H := ⌈pack*R^w*(R^2)^2⌉₊)
    (bits := ⌈pack*R^w*(R^2)^3⌉₊) (D := D) (Ω := Ω) (η := η) (ρ := ρ)
    (δ := δ) (A := A) (B := B) (C := C) (ε := ε) (V := V)
    (Δ := (2:ℝ)^(-((m:ℝ)*R^T))) (localErr := (2:ℝ)^(-(pack*R^(2:ℝ))))
    (localMass := (2:ℝ)^(pack*R^C₀)) τ ζ hζ E₀ Z₀ a M₁ hx hz' ht hg g₂ Y h₂ hY ok values q bad
    deleted ⌊R⌋₊ X₀ hX hval hD hb hz (ha _) hmass
    (lt_of_lt_of_le (by positivity) hη) (lt_of_lt_of_le (by positivity) hρ) hδ hu hl hc hcut
    cost hbits hπ hdir hbad hcard hgood hdist (by positivity) hV hv herr hsmall hlocal hlocalmass

#print axioms hpPureManyWideDyadicFrame
end Q484.Height


