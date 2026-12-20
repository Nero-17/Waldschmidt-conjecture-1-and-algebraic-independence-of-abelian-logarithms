import Q484.SingleCrystal.ChainWideFamilyPointBudget
import Q484.JointCrystal.PureManyDyadicFamily
import Q484.SingleCrystal.ChainManyDyadicGeometry
import Q484.SingleCrystal.ChainWideDyadicModel
import Q484.JointCrystal.PureManyWideDyadicFrame
import Q484.SingleCrystal.ChainWideDirectionBudget
import Q484.SingleCrystal.ChainManyModeData

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal


theorem hpPureManyWideDyadicModel {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : I → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin (d+1))
    (P₀ : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (s : Fin (d+1) → Bool)
    (Z₀ : FrameForms J₀ d) (a : Fin d → Frame J₀ K)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hcompat : ∀ x : Fin d → ℂ,
      (periodForms e P₀ s).x (Fin.cons 0 x) = Z₀.x x ∧
      (∀ i, (periodForms e P₀ s).z i (Fin.cons 0 x) = Z₀.z i x) ∧
      (∀ i, (periodForms e P₀ s).t i (Fin.cons 0 x) = Z₀.t i x) ∧
      (∀ i j, (periodForms e P₀ s).γ i j (Fin.cons 0 x) = Z₀.γ i j x))
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (periods : I → FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (S i))
    (data : FW.ManyModeData E₀ e P₀ periods S)
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 1 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → (∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂) →
    (∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    ∀
    (hx : ∀ l, Z₀.x (symbolDirections M₁ l) = τ (algebraMap K F (a l).scalar))
    (hz' : ∀ i l, Z₀.z i (symbolDirections M₁ l) = τ (algebraMap K F ((a l).z i)))
    (htZ : ∀ i l, Z₀.t i (symbolDirections M₁ l) = τ (algebraMap K F ((a l).t i)))
    (hg : ∀ i j l, Z₀.γ i j (symbolDirections M₁ l) =
      τ (algebraMap K F ((a l).alpha i j)) - (E₀ i).ζ ((E₀ i).q i j) * τ (algebraMap K F ((a l).z i)) +
        (E₀ i).q i j * τ (algebraMap K F ((a l).t i)))
    (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := Z₀
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW g₂ Y (a i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridManyValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    ManyDyadicGeometry (m := m) (k := k) Z E₀ periods S ok p v ((R^v)⁻¹) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
  obtain ⟨cost,hcost,hmode⟩ := data.eventuallyHyp hP v hv
  let M₀ := M₁
  filter_upwards [hmode,hpPureManyDyadicFamily E₀ e P₀ s hP htor Z₀ hcompat periods S fw hadd p v b hv hb cost hcost,
    hpPureManyWideDyadicFrame I K J₀ d k p (b+7) v c hk (by omega), hpWideDirectionBudget k M₀ v p hp,
    wide_point_eventually k 0 p ⌈T⌉₊ b ht, smooth_top.eventually (eventually_ge_atTop 1)]
    with m hmode' hfamily hframe hdir hpoint hR
  intro inst F f alg τ ζ hζ hi h₂ hY hx hzZ htZ hg ok values Cdel pack C₀ w R Z M W point
    hpack hpack' hC₀ hreserve hval hgeo
  obtain ⟨X,bad,Ω,η,ρ,δ,B,hX,hz,hold,hcard,hgood,hdist,hu,hB,hBp,hδ,hη,hρ,
    hη₀,hρ₀,hsafe,haway,hchart,hsize⟩ := hgeo.unpack
  obtain ⟨C,V,hC,hCp,hπ,hdir',hV,hVp,hv'⟩ := hdir ρ hρ
  obtain ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,hsmall⟩ :=
    hfamily ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m)
      K (τ.comp (algebraMap K F)) imag hi Prod.snd X B hB hBp hmode' hsafe haway hchart hsize
  have hR₁ : 1 ≤ R := hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have herr := (hpoint 0 V 0 (by simpa using
    (show 0 ≤ (m:ℝ)*R^b by positivity)) hV hVp (by exact
      (show 0 ≤ (m:ℝ)*R^(b+6) by positivity))).2.1
  have hexp : R^T ≤ R^⌈T⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (Nat.le_ceil _)
  have herr' := herr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg m))))
  have hm : 0 < m := Nat.pos_of_ne_zero (fun eq => by
    have hn := NeZero.ne (m^k)
    exact hn (by rw [eq,zero_pow (by omega : k ≠ 0)]))
  have hj : 0 < jetOrder m := Nat.ceil_pos.mpr (by positivity)
  have hbad := wideDeleted (wideJet k m) hR₀ hj bad hold
  exact hframe F τ ζ hζ imag E₀ Z₀ a M₁ hx hzZ htZ hg g₂ Y h₂ hY ok values q bad
    (D := D) (bitsQ := bits) (ε := (1/2:ℝ)^⌈(m:ℝ)*R^b⌉₊) (V := V) (T := T) X
    hpack hpack' hC₀ hreserve hX hval hA hd hden hall hdeg hheight hB hBp hC hCp hρ hη
    hz hδ hu hπ (fun _ => hdir') hbad hcard hgood hdist hV (fun _ => hv') herr' hsmall

#print axioms hpPureManyWideDyadicModel
end Q484.Height

