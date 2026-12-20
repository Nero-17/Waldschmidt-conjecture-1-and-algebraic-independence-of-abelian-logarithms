import Q484.HeightFull.RankStopSectionTaylor
import Q484.HeightFull.RankStopLeftGrid
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Crystal Q484.Signed.Direct Q484.Scales MarkedProjection ComplexFactor


theorem rankStopSectionModel {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ} {I₁ J₁ : Type} (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I₁ J₁)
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
      let entries := fun u y j => (∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) * jetAtPoint denom W q (point y) u j
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (M t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  obtain ⟨cost,hcost,hmode⟩ := data.eventuallyHyp hP v hv
  let M₀ := jetSymbol (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
  filter_upwards [hmode,hpDyadicFamily E₀ e P₀ s hP htor periods S fw hadd p v b hv hb cost hcost,
    hpDirectionBudget M₀ v p hp, family_point_poly (p+1), eventually_ge_atTop n,
    smooth_top.eventually (eventually_ge_atTop (2^40))] with m hmode' hfamily hdir hpoly hnm hR
  intro inst F f alg τ ζ hζ hi h₂ hY ok values R Z M W point hval hgeo
  obtain ⟨X,bad,Ω,η,ρ,δ,B,hX,hz,hbad,hcard,hgood,hdist,hu,hB,hBp,hδ,hη,hρ,
    hη₀,hρ₀,hsafe,haway,hchart,hsize⟩ := hgeo.unpack
  obtain ⟨C,V,hC,hCp,hπ,hdir',hV,hVp,hv'⟩ := hdir ρ hρ
  obtain ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,hsmall⟩ :=
    hfamily (BoundedFrequency d m) K (τ.comp (algebraMap K F)) imag hi id X B hB hBp hmode' hsafe haway hchart hsize
  refine ⟨q,D,bits,A,hA,hd,hden,hall,hdeg,hheight,?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnv : 1 ≤ (n:ℝ)*V := one_le_mul_of_one_le_of_one_le hn' hV
  have hmax : (n:ℝ)*V ≤ (2:ℝ)^(smoothR m ^ 2 : ℝ) := by
    refine le_trans ?_ hpoly
    rw [pow_succ',mul_comm (m:ℝ) ((m:ℝ)^p),mul_comm (n:ℝ)]
    exact mul_le_mul hVp (by exact_mod_cast hnm) (by positivity) (by positivity)
  have herr := family_point_jet (T:=50) (b:=b) (v:=2) (hn.trans hnm)
    (le_trans (by norm_num) hR) (by omega) hnv hmax
  have aux (β : Type) := rankStopSectionTaylor (J:=jetOrder m) (k:=k) (β:=β) (V:=V)
    n hn ix τ ζ hζ E₀ e P₀ s hP g₂ Y h₂ hY ok values q bad 50 (smoothR m) hR X hX
    hval hρ₀ (fun j z hz => Z.analytic E₀ z (hsafe z hz) j) hcard hgood hV (fun _ => hv') herr hsmall
  rw [show (50:ℝ) = ((50:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨(aux Unit).1,fun {β} => (aux β).2⟩
#print axioms rankStopSectionModel
theorem rankStopSectionActual {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ} {I₁ J₁ : Type} (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I₁ J₁)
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
      let entries := fun u y j => (∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) * jetAtPoint denom W q (point y) u j
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (M t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  obtain ⟨data⟩ := hpModeData E₀ e Λ η lift γ periods S sigma period_eq zeros origin marks distinct
  have hP := analytic_unit e (twistPeriods Λ η) lift γ (by
    rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne)
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (e none).isLt
  filter_upwards [rankStopSectionModel n hn ix E₀ e _ s hP (analytic_torus _ _ _ _) periods S fw hadd data
    g₂ Y imag k p v b hp (by omega) hb ht,
    hp_geometry_eventually (p := p) _ E₀ periods S axes hd (by omega) hv] with m hm hg
  intro inst F f alg τ ζ hζ hi h₂ hY ok values R Z M W point hval hok hphys
  exact hm F τ ζ hζ hi h₂ hY ok values hval
    (hg k (by omega) ok hok hphys)
#print axioms rankStopSectionActual
end Q484.Height

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Crystal Q484.Signed.Direct Q484.Scales MarkedProjection ComplexFactor


theorem rankStopSectionMarked {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ} {I₁ J₁ : Type} (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I₁ J₁)
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (lift : I → Fin 2 → ℂ) (γ : ∀ i, J₀ i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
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
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks E₀ i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let denom := MarkedProjection.denom J₀
      let entries := fun u y j => (∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) * jetAtPoint denom W q (point y) u j
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (M t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  let A := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
  have axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      (A.z i (Pi.single a 1) = periods.a ∨ A.z i (Pi.single a 1) = -periods.a) ∧
      (A.z i (Pi.single b 1) = periods.b ∨ A.z i (Pi.single b 1) = -periods.b) := by
    intro i
    refine ⟨logIndex e i 0, logIndex e i 1, by simp [logIndex], ?_, ?_⟩
    · unfold A
      rw [hpPoleAxis]
      split <;> simp [twistPeriods,period_eq,FW.period]
    · unfold A
      rw [hpPoleAxis]
      split <;> simp [twistPeriods,period_eq,FW.period]
  filter_upwards [rankStopSectionActual n hn ix E₀ e Λ η lift γ s hΩ periods (hpPoleMarks E₀) fw hadd sigma
    period_eq zeros (hpPoleOrigin E₀) (fun i j => (hpPoleSigns E₀ i j).2)
    (hpPoleDistinct E₀ periods π period free) axes g₂ Y imag k p v b hk hp hv hb ht,
    A.physical E₀ periods (hpPoleMarks E₀) sigma.simple zeros (hpPoleOrigin E₀)
      (hpPoleSigns E₀) add hv] with m hm hphys
  intro inst F f alg τ ζ hζ hi h₂ hY ok values R Z M W point hval hok
  exact hm F τ ζ hζ hi h₂ hY ok values hval hok hphys
#print axioms rankStopSectionMarked
end Q484.Height

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Crystal Q484.Signed.Direct Q484.Scales MarkedProjection ComplexFactor


theorem rankStopSectionGrid {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ} {I₁ J₁ : Type} (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I₁ J₁)
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (lift : I → Fin 2 → ℂ) (γ : ∀ i, J₀ i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (kernel : ∀ z, π z = 0 → ∃ l, z = FW.period periods l)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : 51 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ {B : Type} [AddCommGroup B] (D₀ : ∀ i, J₀ i → B)
    (pts : Multiplicative (Fin d → ZMod (m^k)) → I → B)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀),
    let ok := fun y => Good (pts y) D₀
    let R := smoothR m

    let Z := periodForms e (analyticMatrix e (twistPeriods Λ η) lift γ) s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods Λ η) lift γ) s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (∃ emb : B →+ G,
      (∀ i j, π (E₀.q i j) = emb (D₀ i j)) ∧
      (∀ y i, π (Z.z i (hpComplexCenter y)) = emb (pts y i)) ∧
      (∀ x, ok x → GridValues τ (values x) Z E₀
        (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)))) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let denom := MarkedProjection.denom J₀
      let entries := fun u y j => (∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) * jetAtPoint denom W q (point y) u j
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (M t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  filter_upwards [rankStopSectionMarked n hn ix E₀ e Λ η lift γ s hΩ periods fw hadd sigma period_eq zeros
    π period free add g₂ Y imag k p v b hk hp hv hb ht] with m hm
  intro inst F f alg τ ζ hζ hi h₂ hY B _ D₀ pts values ok R Z M W point joint
  obtain ⟨emb,hD,hpts,hval⟩ := joint
  exact hm F τ ζ hζ hi h₂ hY ok values hval
    (fun y => hpPoleGood E₀ Z periods π emb D₀ hD kernel (hpComplexCenter y) (pts y) (hpts y))
#print axioms rankStopSectionGrid
end Q484.Height


