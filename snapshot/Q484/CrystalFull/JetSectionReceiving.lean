import Q484.CrystalFull.JetSectionEval
import Q484.CrystalFull.JetSectionShort
import Q484.CrystalFull.JetLabelLift
import Q484.CrystalFull.JetAtPoint

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve
variable {K R R' F : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [CommRing R] [CommRing R'] [Field F] [CharZero F]

noncomputable def jetSectionTriple (E : WeierstrassCurve F) (P : E.toAffine.Point)
    (b : F) (g : F →+* K) : Fin 3 → K :=
  ![g (affineCoords E.toAffine P false + E.b₂/12),
    g (2*affineCoords E.toAffine P true + E.a₁*affineCoords E.toAffine P false + E.a₃),g b]

set_option maxHeartbeats 1700000 in
theorem jetSection_receiving [CompleteSpace K] (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    (u : K) (hu : ‖u‖ < 1) (e : PowerSeries R →+* K) (ex : e PowerSeries.X = u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s)*u^n) (e s))
    (φ : PowerSeries R →+* R') (j : R' →+* F) (g : F →+* K)
    (bound : ∀ a, ‖g (j a)‖ ≤ 1) (fx : g (j (φ PowerSeries.X)) = u)
    (fc : ∀ a, g (j (φ (PowerSeries.C a))) = i a)
    (W : WeierstrassCurve (PowerSeries R)) (E : WeierstrassCurve F)
    (target : E = W.map (j.comp φ)) (P : E.toAffine.Point) (b : F)
    (x y d : PowerSeries R) (hx : j (φ x) = affineCoords E.toAffine P false)
    (hy : j (φ y) = affineCoords E.toAffine P true) (hd : j (φ d) = b-E.a₁/2) :
    (fun a => e (jetLongNumerator W.a₁ W.a₃ W.b₂ x y d a) / 12) =
      jetSectionTriple E P b g := by
  have ev := jetSection_eval_unique i hi u hu e ex es (g.comp (j.comp φ))
    (fun s => bound (φ s)) fx fc
  have a₁ : j (φ W.a₁) = E.a₁ := by rw [target]; rfl
  have a₃ : j (φ W.a₃) = E.a₃ := by rw [target]; rfl
  have b₂ : j (φ W.b₂) = E.b₂ := by rw [target,map_b₂]; rfl
  rw [jetLong_specialize,ev]
  simp only [RingHom.comp_apply,a₁,a₃,b₂,hx,hy,hd,jetSectionTriple,map_add,map_mul,map_sub,
    map_div₀,map_ofNat,sub_add_cancel]

variable {σ I : Type*} [Fintype σ]

theorem jetSection_receiving_s (e : PowerSeries R →+* K) (z : I × Fin 3 → PowerSeries R)
    (E : WeierstrassCurve F) (P : I → E.toAffine.Point) (b : I → F) (g : F →+* K)
    (c : I → K) (v : I → σ → Fin 2 → K)
    (ev : ∀ j, (fun a => e (z (j,a))/12) = jetSectionTriple E (P j) (b j) g) :
    ∀ j : I × Fin 3, e (z j)/12 = MvPowerSeries.constantCoeff
      (jetAtPoint (jetSectionTriple E (P j.1) (b j.1) g) (c j.1) (v j.1) j.2) := by
  rintro ⟨j,a⟩
  exact (congrFun (ev j) a).trans ((jetAtPoint_spec _ _ _).1 a).symm

end Q484.CrystalFull
