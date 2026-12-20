import Q484.HeightFull.RankStopSectionLeft
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
open MarkedProjection ComplexFactor
variable {I K F β : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)] [Field K] [Field F] [Algebra K F]
    {d N J ℓ H bits D k m : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G
local notation "R₀" => Fin k × β
local notation "U" => (Fin k × β) × BoundedFrequency d m

open Q484.Signed.Direct Q484.Crystal
theorem rankStopSectionTaylor {A B : Type} (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col A B) (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (hP : IsUnit P₀.det)
    (g₂ : K) (Y : ∀ i, J₀ i → K) (h₂ : τ (algebraMap K F g₂) = E₀.g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j))
    (ok : G → Prop) (v : G → Values (F := F) J₀)
    (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K)
    (bad : Finset G) (T : ℕ) (R : ℝ) (hr : 2^40 ≤ R)
    {ρ ε V : ℝ}
    (X₀ : Set (Fin d → ℂ))
    (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀) :
    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (v x)
    let denom := MarkedProjection.denom J₀
    let b := Z.chart E₀
    (∀ x, ok x → GridValues τ (v x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (0 < ρ) →
    (∀ j, AnalyticOnNhd ℂ (fun z => b z j) X₀) →
    (bad.card * ⌊R⌋₊^40 ≤ Fintype.card G) →
    (∀ x ∉ bad, ok x) →
    (1 ≤ V) →
    (∀ r i, (J : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
    (ε * ((n:ℝ)*V)^J ≤ (2:ℝ)^(-((m:ℝ)*R^T))) →
    (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (τ.comp (algebraMap K F)) (q u)) -
      Complex.exp (sourceModeLinear u x)‖ ≤ ε) →
    let values := fun u y j => (∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) * jetAtPoint denom W q (point y) u j
    let raw := fun u => productJet J (values u)
    let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
    (deleted:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card (A₀) ∧
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (raw w).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => sectionMatrix n ix (M t.1)) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)) := by
  intro Z M W point denom b hval hρ hana hcard hgood hV hv herr hsmall values raw deleted
  have h₁ : 1 ≤ R := le_trans (by norm_num) hr
  have hbad : Fintype.card (JetIndex d J) * bad.card ≤ deleted :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (pow_pos (Nat.floor_pos.mpr h₁) _)).mpr hcard)
  constructor
  · have h₃₁ : (deleted:ℝ)*R^31 ≤ Fintype.card (A₀) := by
      rw [Fintype.card_prod]
      exact Q484.ReceivingFull.chosen_deleted_alpha _ _ hr
    rw [one_mul,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h₁ (by decide : 30 ≤ 31)) (Nat.cast_nonneg _)).trans h₃₁)
  · obtain ⟨hx,hz,ht,hg⟩ := frame_axes e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s
      (τ.comp (algebraMap K F)) hP
    have hgrid := pointGrid τ g₂ Y (standardFrame (L := K) e) Z E₀ M ok v
      (fun x => Q484.FourierCut.gridPoint (residuePoint x.toAdd)) ∅ 0 h₂ hY
      (fun _ => hx) (fun _ => hz) (fun _ => ht) (fun _ => hg) hval
    refine hpLeftRows (J:=J) (deleted:=deleted) (ε:=(2:ℝ)^(-((m:ℝ)*R^T))) (fun a => sectionMatrix n ix (M a)) τ ζ hζ (fun u y => values u.2 (Multiplicative.ofAdd y)) (fun _ _ => bad)
      (by positivity) (fun _ _ => hbad) ?_
    intro r w y hy j hj
    have hok := (valid (ok y) (v y)).mpr (hgood y hy)
    obtain ⟨he,hd⟩ := hgrid y hok (by rw [mul_zero]; exact Metric.infDist_nonneg)
    let p := fun i => (Q484.FourierCut.gridPoint (residuePoint y.toAdd) i : ℂ)
    have hev (Q : MvPolynomial (Unit × P J₀) K) :
        τ (orbitBaseJet denom (point y) Q) = eval (b p) (MvPolynomial.map (τ.comp (algebraMap K F)) Q) := by
      unfold orbitBaseJet
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ia ib => simp only [map_add,ia,ib]
      | mul_X a i ia => rw [map_mul,map_mul,map_mul,map_mul,ia,map_X,eval_X]; congr 1; simpa [b,p,point,denom] using he i
    change ‖τ ((∏ i, chosenColumnFactor (n:F) (ix i) ^ j i) *
      jetAtPoint denom W q (point y) w j) - hpMode (sectionMatrix n ix (M r.1)) w y.toAdd j‖ ≤ _
    have hfac (x : Col A B) : τ (chosenColumnFactor (n:F) x) = chosenColumnFactor (n:ℂ) x := by
      cases x <;> simp [chosenColumnFactor]
    rw [map_mul,jetAtPoint_on _ _ _ _ hok,hev,sectionMode,map_prod]
    simp only [map_pow,hfac,← mul_sub,norm_mul]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnorm (x : Col A B) : ‖chosenColumnFactor (n:ℂ) x‖ ≤ (n:ℝ) := by
      cases x <;> simp [chosenColumnFactor,hn']
    have hbnd : ‖∏ i, chosenColumnFactor (n:ℂ) (ix i) ^ j i‖ ≤ (n:ℝ)^J := by
      rw [norm_prod]
      simp only [norm_pow]
      calc
        _ ≤ ∏ i, (n:ℝ)^j i := Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm (ix i)) _)
        _ ≤ _ := by rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hn' hj.le
    have happ := taylorResidueJet (M r.1) w y.toAdd (τ.comp (algebraMap K F)) W q b w
      hρ hV (hv r.1) (le_refl (ε * V^J)) (fun i => (hana i).mono (hX y hy)) (hd r.1)
      (fun z h => hsmall w z (hX y hy z h)) j hj
    refine (mul_le_mul hbnd happ (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_pow] at herr
    convert herr using 1 <;> ring
#print axioms rankStopSectionTaylor
end Q484.Height
