import Q484.HeightFull.MarkedUnitFixedMap
import Q484.HeightFull.MarkedUnitFixedData
import Q484.HeightFull.MarkedUnitMapPoint

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Local Q484.AddChange Real NumberField
open scoped Classical
set_option maxHeartbeats 2000000
variable {K G : Type} [Field K] [NumberField K] [AddCommGroup G] {g₂ g₃ : K}

theorem markedUniformDivision
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Kˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (Y₀ : G) (q A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0) :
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
      ∀ (Y : J) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • f Y₀ →
        r Y ≠ 0 → r Y ≠ ι q → r Y ≠ -(ι q) →
        ∀ L : ℝ, jointEnvelope (fun z => ∃ w ∈ slopeWindow (ι q) (ι ∘ t),
          markedX (r Y+w) = z) L →
        jointEnvelope (fun z => (markedCoordinate r κ' V hV Y : F) = z ∨
          (markedCoordinate r κ' V hV Y : F)⁻¹ = z) (66*H + 7*L + 9*log (600^3*1200)) := by
  obtain ⟨t,a,d,D,ht,ht₀,htq,hD,_,works⟩ := markedBaseBudget q A hA
  obtain ⟨H,hH,ext⟩ := markedFixedData p κ W hW a d Y₀ q t D hD
  refine ⟨t,H,ht,ht₀,htq,hH,?_⟩
  intro F J _ _ _ _ σ ι r κ' V hV f hκ hv hproj law Y N m hn hm eq h0 hp hneg L extra
  obtain ⟨u,v,hu,hv',cost,uf,ug,vf,vg⟩ := ext F
  have estimate := works F J (σ g₂) (σ g₃) ι (markedMapPoint_injective σ g₂ g₃)
    r κ' V hV law
  have values := markedFixedValue_from_base σ ι q t D rfl rfl
    (fun x => (markedMapPoint_X σ x).symm) (markedMapPoint_Y σ q).symm
  have units := markedFixedUnit_from_base σ ι p κ W hW r κ' V hV f hκ hv a d Y₀ hproj
  refine markedLocalTotal r κ' V hV (ι q) (ι ∘ t) (ι ∘ a) (fun i j k l => ι (d i j k l))
    (ι '' D) estimate (f Y₀) Y N m hn hm eq h0 hp hneg H L u v hu hv' cost ?_ ?_ ?_ ?_ extra
  · intro w z hz
    obtain ⟨x,hx,rfl⟩ := values z hz
    exact vf w x hx
  · intro w z hz
    obtain ⟨x,hx,rfl⟩ := values z hz
    exact vg w x hx
  · intro w z hz
    obtain ⟨x,hx,rfl⟩ := units z hz
    exact uf w x hx
  · intro w z hz
    obtain ⟨x,hx,rfl⟩ := units z hz
    exact ug w x hx

#print axioms markedUniformDivision
end Q484.HeightFull
