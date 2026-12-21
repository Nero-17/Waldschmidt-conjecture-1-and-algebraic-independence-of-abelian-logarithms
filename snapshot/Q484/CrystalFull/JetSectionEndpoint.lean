import Q484.CrystalFull.JetSectionReceiving
import Q484.CrystalFull.JetTransportLong

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve PowerSeries
variable {K R R' F I : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [CommRing R] [CommRing R'] [Field F] [CharZero F]

set_option maxHeartbeats 1500000 in
theorem jetSection_longAt (e : PowerSeries R →+* K)
    (φ : PowerSeries R →+* R') (j : R' →+* F) (g : F →+* K)
    (ev : e = g.comp (j.comp φ))
    (W : WeierstrassCurve (PowerSeries R)) (E : WeierstrassCurve F)
    (target : E = W.map (j.comp φ)) (P : I → E.toAffine.Point) (b : I → F)
    (x y d : I → PowerSeries R)
    (coords : ∀ t, j (φ (x t)) = affineCoords E.toAffine (P t) false ∧
      j (φ (y t)) = affineCoords E.toAffine (P t) true ∧ j (φ (d t)) = b t-E.a₁/2) :
    jetLongAt e W.a₁ W.a₃ W.b₂ x y d =
      fun t => jetSectionTriple E (P t.1) (b t.1) g t.2 := by
  have a₁ : j (φ W.a₁) = E.a₁ := by rw [target]; rfl
  have a₃ : j (φ W.a₃) = E.a₃ := by rw [target]; rfl
  have b₂ : j (φ W.b₂) = E.b₂ := by rw [target,map_b₂]; rfl
  funext t
  obtain ⟨hx,hy,hd⟩ := coords t.1
  simp only [jetLongAt,ev,RingHom.comp_apply,a₁,a₃,b₂,hx,hy,hd,jetSectionTriple,
    map_add,map_mul,map_sub,map_div₀,map_ofNat,sub_add_cancel]

theorem jetSection_longAt_center (i : R →+* K)
    (φ : PowerSeries R →+* R') (j : R' →+* F) (g : F →+* K)
    (fx : g (j (φ X)) = 0) (fc : ∀ a, g (j (φ (C a))) = i a)
    (W : WeierstrassCurve (PowerSeries R)) (E : WeierstrassCurve F)
    (target : E = W.map (j.comp φ)) (P : I → E.toAffine.Point) (b : I → F)
    (x y d : I → PowerSeries R)
    (coords : ∀ t, j (φ (x t)) = affineCoords E.toAffine (P t) false ∧
      j (φ (y t)) = affineCoords E.toAffine (P t) true ∧ j (φ (d t)) = b t-E.a₁/2) :
    jetLongAt (i.comp constantCoeff) W.a₁ W.a₃ W.b₂ x y d =
      fun t => jetSectionTriple E (P t.1) (b t.1) g t.2 := by
  refine jetSection_longAt _ φ j g ?_ W E target P b x y d coords
  ext1 s
  obtain ⟨t,ht⟩ := X_dvd_iff.mpr (show constantCoeff (s-C (constantCoeff s)) = 0 by simp)
  change i (constantCoeff s) = g (j (φ s))
  conv_rhs => rw [sub_eq_iff_eq_add.mp ht]
  rw [map_add,map_mul,map_add,map_mul,map_add,map_mul,fx,zero_mul,zero_add,fc]

theorem jetSection_longAt_receiving (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    (u : K) (hu : ‖u‖ < 1) (e : PowerSeries R →+* K) (ex : e X = u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (coeff n s)*u^n) (e s))
    (φ : PowerSeries R →+* R') (j : R' →+* F) (g : F →+* K)
    (bound : ∀ a, ‖g (j a)‖ ≤ 1) (fx : g (j (φ X)) = u)
    (fc : ∀ a, g (j (φ (C a))) = i a)
    (W : WeierstrassCurve (PowerSeries R)) (E : WeierstrassCurve F)
    (target : E = W.map (j.comp φ)) (P : I → E.toAffine.Point) (b : I → F)
    (x y d : I → PowerSeries R)
    (coords : ∀ t, j (φ (x t)) = affineCoords E.toAffine (P t) false ∧
      j (φ (y t)) = affineCoords E.toAffine (P t) true ∧ j (φ (d t)) = b t-E.a₁/2) :
    jetLongAt e W.a₁ W.a₃ W.b₂ x y d =
      fun t => jetSectionTriple E (P t.1) (b t.1) g t.2 :=
  jetSection_longAt e φ j g (jetSection_eval_unique i hi u hu e ex es (g.comp (j.comp φ))
    (fun s => bound (φ s)) fx fc) W E target P b x y d coords

end Q484.CrystalFull
