import Q484.HeightFull.MarkedUnitLocalTotal
import Q484.HeightFull.MarkedUnitMapConstants
import Q484.HeightFull.MarkedUnitMapWindow
namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {K F G J : Type} [Field K] [Field F] [CharZero K] [CharZero F]
    [AddCommGroup G] [AddCommGroup J] {g₂ g₃ : K} {c₂ c₃ : F}
    (σ : K →+* F) (ι : (markedShort g₂ g₃).Point →+ (markedShort c₂ c₃).Point)

theorem markedFixedValue_from_base
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point)
    (D : Set (markedShort g₂ g₃).Point)
    (h₂ : σ g₂ = c₂) (h₃ : σ g₃ = c₃)
    (hx : ∀ x, σ (markedX x) = markedX (ι x)) (hy : σ (markedY q) = markedY (ι q))
    (z : F) (hz : MarkedFixedValue (ι q) (ι ∘ t) (ι '' D) z) :
    ∃ u : K, MarkedFixedValue q t D u ∧ σ u = z := by
  rcases hz with rfl|rfl|rfl|⟨_,⟨x,hx',rfl⟩,rfl⟩|⟨w,hw,hn,rfl⟩
  · exact ⟨_,.inl rfl,by rw [map_div₀,h₂,map_ofNat]⟩
  · exact ⟨_,.inr (.inl rfl),h₃⟩
  · exact ⟨_,.inr (.inr (.inl rfl)),by rw [map_inv₀,hy]⟩
  · exact ⟨_,.inr (.inr (.inr (.inl ⟨x,hx',rfl⟩))),hx x⟩
  · have hmem : w ∈ ι '' (↑(slopeWindow q t) : Set (markedShort g₂ g₃).Point) := by
      rw [image_slopeWindow]; exact hw
    obtain ⟨x,hx',rfl⟩ := hmem
    have hn' : x ≠ 0 := fun e => hn (by rw [e,map_zero])
    exact ⟨_,.inr (.inr (.inr (.inr ⟨x,hx',hn',rfl⟩))),hx x⟩

theorem markedFixedUnit_from_base
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Kˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (r : J →+ (markedShort c₂ c₃).Point) (κ' : r.ker ≃+ Additive Fˣ)
    (V : (markedShort c₂ c₃).Point → J) (hV : ∀ x, r (V x) = x)
    (f : G →+ J)
    (hκ : ∀ z : p.ker, ∀ w : r.ker, f z.val = w.val →
      Units.map σ.toMonoidHom (κ z).toMul = (κ' w).toMul)
    (hVmap : ∀ x, f (W x) = V (ι x))
    (a : Fin 4 → (markedShort g₂ g₃).Point)
    (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point)
    (Y₀ : G) (hproj : ι (p Y₀) = r (f Y₀))
    (z : Fˣ) (hz : MarkedFixedUnit r κ' V hV (ι ∘ a) (fun i j k l => ι (d i j k l)) (f Y₀) z) :
    ∃ u : Kˣ, MarkedFixedUnit p κ W hW a d Y₀ u ∧ Units.map σ.toMonoidHom u = z := by
  obtain ⟨base,constant⟩ := map_window_constants p κ W hW r κ' V hV σ f ι hκ hVmap a d Y₀ hproj
  rcases hz with ⟨i,rfl⟩ | ⟨i,j,k,l,rfl⟩
  · exact ⟨_,.inl ⟨i,rfl⟩,base i⟩
  · exact ⟨_,.inr ⟨i,j,k,l,rfl⟩,constant i j k l⟩

#print axioms markedFixedValue_from_base
#print axioms markedFixedUnit_from_base
end Q484.HeightFull

