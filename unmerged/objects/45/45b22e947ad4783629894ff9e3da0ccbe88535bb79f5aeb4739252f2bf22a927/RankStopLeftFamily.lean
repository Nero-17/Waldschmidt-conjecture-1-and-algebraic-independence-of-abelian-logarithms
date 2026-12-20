import Q484.HeightFull.ChosenJointLeftSample
import Q484.HeightComplex.DyadicActual
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


theorem rankStopLeftModel {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (periods : FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable periods (S i)) (hadd : ∀ i, FW.Addition periods E₀ i (S i))
    (data : FW.ModeData E₀ e P₀ periods S)
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b : ℕ) (hp : 2 ≤ p) (hv : 1 ≤ v)
    (hb : v+3 ≤ b) (ht : 51 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀),
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    DyadicGeometry (m := m) (k := k) Z E₀ periods S ok p v ((R^v)⁻¹) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let denom := MarkedProjection.denom J₀
      let entries := fun u y => jetAtPoint denom W q (point y) u
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => M t.1) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  obtain ⟨cost,hcost,hmode⟩ := data.eventuallyHyp hP v hv
  let M₀ := jetSymbol (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
  filter_upwards [hmode,hpDyadicFamily E₀ e P₀ s hP htor periods S fw hadd p v b hv hb cost hcost,
    hpDirectionBudget M₀ v p hp, family_point_poly p, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop (2^40))] with m hmode' hfamily hdir hpoly hm hR
  intro inst F f alg τ ζ hζ hi h₂ hY ok values R Z M W point hval hgeo
  obtain ⟨X,bad,Ω,η,ρ,δ,B,hX,hz,hbad,hcard,hgood,hdist,hu,hB,hBp,hδ,hη,hρ,
    hη₀,hρ₀,hsafe,haway,hchart,hsize⟩ := hgeo.unpack
  obtain ⟨C,V,hC,hCp,hπ,hdir',hV,hVp,hv'⟩ := hdir ρ hρ
  obtain ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,hsmall⟩ :=
    hfamily (BoundedFrequency d m) K (τ.comp (algebraMap K F)) imag hi id X B hB hBp hmode' hsafe haway hchart hsize
  refine ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,?_⟩
  have aux (β : Type) := chosenJointLeftSample (k:=k) (β:=β) (V:=V) τ ζ hζ E₀ e P₀ s hP g₂ Y h₂ hY ok values q bad b 2 hm hR (by omega) X hX
    hval hρ₀ (fun j z hz => Z.analytic E₀ z (hsafe z hz) j) hcard hgood hV (fun _ => hv') (hVp.trans hpoly) hsmall
  exact ⟨(aux Unit).1,fun {β} => (aux β).2⟩
#print axioms rankStopLeftModel
theorem rankStopLeftActual {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (lift : I → Fin 2 → ℂ) (γ : ∀ i, J₀ i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable periods (S i)) (hadd : ∀ i, FW.Addition periods E₀ i (S i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    (origin : ∀ i, 0 ∈ S i) (marks : ∀ i j, -E₀.q i j ∈ S i)
    (distinct : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k, u-v = FW.period periods k → u = v)
    (axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      ((periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single a 1) = periods.a ∨ (periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single a 1) = -periods.a) ∧
      ((periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single b 1) = periods.b ∨ (periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s).z i (Pi.single b 1) = -periods.b))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : 51 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀),
    let R := smoothR m

    let Z := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods Λ η) lift γ) s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
      (∀ i, FW.away periods (S i) (4*(R^50)⁻¹) (Z.z i x)) →
      Z.safe E₀ x ∧ (∀ j, ‖Z.chart E₀ x j‖ ≤ R^154) ∧
      ‖Z.x x‖ ≤ R^v ∧ ∀ i, ‖Z.t i x - E₀.ζ (Z.z i x)‖ ≤ R^v) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let denom := MarkedProjection.denom J₀
      let entries := fun u y => jetAtPoint denom W q (point y) u
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => M t.1) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  obtain ⟨data⟩ := hpModeData E₀ e Λ η lift γ periods S sigma period_eq zeros origin marks distinct
  have hP := analytic_unit e (twistPeriods Λ η) lift γ (by
    rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne)
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (e none).isLt
  filter_upwards [rankStopLeftModel E₀ e _ s hP (analytic_torus _ _ _ _) periods S fw hadd data
    g₂ Y imag k p v b hp (by omega) hb ht,
    hp_geometry_eventually (p := p) _ E₀ periods S axes hd (by omega) hv] with m hm hg
  intro inst F f alg τ ζ hζ hi h₂ hY ok values R Z M W point hval hok hphys
  exact hm F τ ζ hζ hi h₂ hY ok values hval
    (hg k (by omega) ok hok hphys)
#print axioms rankStopLeftActual
end Q484.Height
