import Q484.HeightFull.MarkedUnitAway

import Q484.HeightFull.MarkedUnitFixedMap
import Q484.HeightFull.MarkedUnitFixedData
import Q484.HeightFull.MarkedUnitMapPoint

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Local Q484.AddChange Real NumberField
open NumberField
open scoped Classical
set_option maxHeartbeats 2000000
variable {K G : Type} [Field K] [NumberField K] [AddCommGroup G] {g₂ g₃ : K}

theorem markedAwayDivision
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Kˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (Y₀ : G) (q A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0)
    :
    ∃ (t : Fin 3 → (markedShort g₂ g₃).Point) (H : ℝ), Function.Injective t ∧
      (∀ i, t i ≠ 0) ∧ (∀ i, t i ≠ q) ∧ 0 ≤ H ∧
      ∀ (F J : Type) [Field F] [NumberField F] [Algebra K F] [AddCommGroup J],
      let σ := algebraMap K F
      let ι := markedMapPoint σ g₂ g₃
      ∀ (r : J →+ (markedShort (σ g₂) (σ g₃)).Point) (κ' : r.ker ≃+ Additive Fˣ)
      (V : (markedShort (σ g₂) (σ g₃)).Point → J) (hV : ∀ x, r (V x) = x)
      (f : G →+ J), (∀ z : p.ker, ∀ w : r.ker, f z.val = w.val →
        Units.map σ.toMonoidHom (κ z).toMul = (κ' w).toMul) →
      (∀ x, f (W x) = V (ι x)) → ι (p Y₀) = r (f Y₀) →
      (∀ {L : Type} [NormedField L] (τ : F →+* L) (D R B : ℝ), 0 ≤ D →
        ‖(τ (markedY (ι q)))⁻¹‖ ≤ exp D →
        (R = 100*exp D ∧ B = log (600^3*1200) + 7*D) ∨
        (IsUltrametricDist L ∧ R = exp D ∧ B = 7*D) →
        pairFactorBound r κ' V hV τ (fun z => τ (markedX z)) (ι q) (ι ∘ t) R B) →
      ∃ cost : FinitePlace F → ℝ, (∀ v, 0 ≤ cost v) ∧ (∀ s, coefficientCost s cost (fun _ => 0) ≤ H) ∧
      ∀ (v : FinitePlace F) (Y : J) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • f Y₀ →
        r Y ≠ 0 → r Y ≠ ι q → r Y ≠ -(ι q) →
        
      ∀ (M : ℕ), 0 < M → (∀ w ∈ slopeWindow (ι q) (ι ∘ t), r Y+w ≠ 0 → v (markedX (r Y+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) →
      Real.log (max 1 (max (v (markedCoordinate r κ' V hV Y : F)) (v ((markedCoordinate r κ' V hV Y : F)⁻¹)))) ≤ 66*cost v+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
  obtain ⟨t,a,d,D,ht,ht₀,htq,hD,_,works⟩ := markedBaseBudget q A hA
  obtain ⟨H,hH,ext⟩ := markedFixedData p κ W hW a d Y₀ q t D hD
  refine ⟨t,H,ht,ht₀,htq,hH,?_⟩
  intro F J _ _ _ _ σ ι r κ' V hV f hκ hv hproj law
  obtain ⟨cost,g,hf,hg,hcost,uf,_,vf,_⟩ := ext F
  refine ⟨cost,hf,?_,?_⟩
  · intro s
    apply le_trans _ (hcost s)
    unfold coefficientCost
    apply add_le_add le_rfl
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (by positivity)
  intro v Y N m hn hm eq h0 hp hneg M hM extra
  have estimate := works F J (σ g₂) (σ g₃) ι (markedMapPoint_injective σ g₂ g₃)
    r κ' V hV law
  have values := markedFixedValue_from_base σ ι q t D rfl rfl
    (fun x => (markedMapPoint_X σ x).symm) (markedMapPoint_Y σ q).symm
  have units := markedFixedUnit_from_base σ ι p κ W hW r κ' V hV f hκ hv a d Y₀ hproj
  have hx : ∀ z, MarkedFixedValue (ι q) (ι ∘ t) (ι '' D) z → v z ≤ exp (cost v) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := values z hz
    exact vf v x hx
  have hu : ∀ z, MarkedFixedUnit r κ' V hV (ι ∘ a) (fun i j k l => ι (d i j k l)) (f Y₀) z →
      |modulus v.val z| ≤ cost v := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := units z hz
    exact uf v x hx
  exact estimate.away v (cost v) (hf v) hx (f Y₀) hu Y N m hn hm eq h0 hp hneg M hM extra
#print axioms markedAwayDivision
end Q484.HeightFull

