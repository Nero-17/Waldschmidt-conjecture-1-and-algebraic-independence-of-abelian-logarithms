import Q484.Katz.Entry77FullDyadicPhysical
import Q484.Katz.Entry77FullDyadicModel
import Q484.Katz.Entry77ColumnFull
import Q484.PositiveSection.RegisterPhysicalBound
open Q484.PositiveSection
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal



local notation "Idx" => Option Unit × Fin 2
local notation "Labels₀" => (fun _ : Idx => Empty)
theorem entry77ColumnFullModel {K : Type} [Field K] [NumberField K] {d : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter Unit)
    (U B : Q484.CrystalFull.Frame ℂ) (hu : U.det = modeTau) (hb : B.det ≠ 0)
    (E₀ : Idx → EllipticChart Labels₀)
    (g₂ : Idx → K) (Y : ∀ i, Labels₀ i → K) (imag : K)
    (k p v d₀ c aux : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 1 ≤ v) (hd₀ : 4 < d₀)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let e := manyPairIndex h
    let P₀ := manyPairPeriod h U (fun _ => U*B)
    let s := fun _ : Fin (d+1) => false
    let M₁ := jetSymbol (algebraicMatrix e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s)
    let a := standardFrame (L:=K) e
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
    ∀ (htor : modeTorColumns P₀ e)
    (periods : Idx → FW.Periods) (S : Idx → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (S i))
    (data : FW.ManyModeData E₀ e P₀ periods S),
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → (∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂) →
    (∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    ∀ (r₀ : Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊)
    (ok : Multiplicative (Fin (d+1) → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin (d+1) → ZMod (m^k)) → Values (F := F) Labels₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW g₂ Y (a i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridManyValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    ManyDyadicGeometry (m := m) (k := k) Z E₀ periods S ok p v ((R^v)⁻¹) →
    let dBox := max (k+75) (b+6)
    let cutoff := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let prec := precision 0 m aux
    let M₀ := ⌈prec * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M₀+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M₀)
    ∃ (q : BoundedFrequency (d+1) m → MvPolynomial (Unit × P Labels₀) K) (bitsQ bad : ℕ) (H : ℝ),
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * prec) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    bad * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (Multiplicative (Fin (d+1) → ZMod (m^k))) ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) ∧
    let J := wideJet k m
    let raw := fun u => productJet J (fun x : Multiplicative (Fin (d+1) → ZMod (m^k)) => jetAtPoint (MarkedProjection.denom Labels₀) W q (point x) u)
    ∀ (χ : Multiplicative (Fin (d+1) → ZMod (m^k)) → Multiplicative (Fin (d+1) → ZMod (m^k)) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin (d+1))
      (pick : Fin k → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin (d+1))
      (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun _ => M₁) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊, ∃ L E' : Matrix (JetIndex (d+1) J × Multiplicative (Fin (d+1) → ZMod (m^k))) (JetIndex (d+1) J × Multiplicative (Fin (d+1) → ZMod (m^k))) ℂ,
        (raw (activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices (d+1) J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by

  intro e P₀ s M₁ a b htor periods S fw hadd data
  have hP : IsUnit P₀.det := manyPairPeriod_unit h U (fun _ => U*B)
    (hu.symm ▸ tau_ne) (fun _ => by rw [Matrix.det_mul,hu]; exact mul_ne_zero tau_ne hb)
  obtain ⟨C,hC⟩ := (Set.finite_range (fun ij : Fin (d+1) × Fin (d+1) => ‖M₁ ij.1 ij.2‖)).bddAbove
  have bound (i j) : ‖M₁ i j‖ ≤ max 1 C := (hC (Set.mem_range_self (i,j))).trans (le_max_right _ _)
  filter_upwards [entry77FullDyadicModel E₀ e P₀ s M₁ a hP htor periods S fw hadd data g₂ Y imag k p v b c
    ((d₀+1:ℕ):ℝ) hk hp hv (le_max_left _ _) (by rw [Nat.ceil_natCast]; exact le_max_right _ _),
    registerPhysicalBound (d+1) hd₀ (le_max_left (1:ℝ) C), eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 2)] with m model reg hm hr
  intro inst F _ _ τ ζ hζ hi hg hY r₀ ok values Cdel pack C₀ w R Z M W point hpack hpack' hC₀ hreserve hval hgeo
  obtain ⟨hx,hz,ht,hγ⟩ := frame_axes e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j)
    P₀ s (τ.comp (algebraMap K F)) hP
  exact entry77FullDyadicPhysical (aux:=aux) (v:=v) (c:=c) (C:=Cdel) (pack:=pack) (C₀:=C₀)
    τ ζ imag W r₀ M₁ point (Nat.succ_pos _) hm hr reg bound n D₀ d₁ hQ hF
    (model F τ ζ hζ hi hg hY hx hz ht hγ ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval hgeo)
#print axioms entry77ColumnFullModel
end Q484.Height
