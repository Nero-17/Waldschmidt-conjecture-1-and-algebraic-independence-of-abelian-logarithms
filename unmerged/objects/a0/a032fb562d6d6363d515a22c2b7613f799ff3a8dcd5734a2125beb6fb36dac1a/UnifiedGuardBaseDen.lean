import Q484.Local.EnvelopeIdeal
import Q484.Smooth.Principal
import Q484.MixedFull.JetPolynomialCost
namespace Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Mixed Q484.PositiveSection NumberField MvPolynomial
open scoped NumberField Classical
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

theorem guardBaseDen (φ : K →+* F) {U : K → Prop} {H : ℝ} (hU : jointEnvelope U H) :
    ∃ n : ℕ, 0 < n ∧ Real.log (n:ℝ) ≤ H * Module.finrank ℚ K ∧
      ∀ x, U x → IdealClears (Ideal.span {(n : 𝓞 F)}) (φ x) := by
  obtain ⟨D,hD,hd,hc⟩ := hU.ideal
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD)
  have hf : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨D.absNorm,hn,(div_le_iff₀ hf).mp hd,?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := hc x hx _ (Ideal.absNorm_mem D)
  rw [map_natCast] at hb
  apply idealClears_natCast
  have hi : IsIntegral ℤ ((D.absNorm : K) * x) := by
    rw [hb]
    exact RingOfIntegers.isIntegral_coe b
  have h := IsIntegral.map φ.toIntAlgHom hi
  change IsIntegral ℤ (φ ((D.absNorm : K) * x)) at h
  rwa [map_mul,map_natCast] at h

theorem guardJetDen {A U : Type} [Fintype A] {n : ℕ}
    (φ : K →+* F) (W : Fin n → A → MvPolynomial A K) (q : U → MvPolynomial A K)
    (J d e : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := K) (fun z => ∃ u j, (q u).coeff j = z) H)
    (hw : jointEnvelope (K := K) (fun z => ∃ i j a, (W i j).coeff a = z) G) :
    ∃ b : ℕ, 0 < b ∧ Real.log (b:ℝ) ≤ zeroWordHeight A n J d e H G * Module.finrank ℚ K ∧
      ∀ u k, (∑ i, k i) ≤ J → ∀ t,
        IdealClears (Ideal.span {(b : 𝓞 F)}) (φ ((mixedJetPoly W q u k).coeff t)) := by
  obtain ⟨b,hb,hl,hc⟩ := guardBaseDen φ (mixedJetPoly_cost W q J d e H G hd he hq hw).2
  exact ⟨b,hb,hl,fun u k hk t => hc _ ⟨u,⟨k,(mem_discIndices _ _ _).mpr hk⟩,t,rfl⟩⟩

theorem guardRationalProduct {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    let D := Ideal.span {(a : 𝓞 F)}
    let E := Ideal.span {(b : 𝓞 F)}
    let n := a*b^r
    0 < n ∧ (n : 𝓞 F) ∈ D * E^r ∧
      normalizedLogNorm (D * E^r) = Real.log (a:ℝ) + r*Real.log (b:ℝ) ∧
      (n:ℝ) = Real.exp (Real.log (a:ℝ) + r*Real.log (b:ℝ)) := by
  intro D E n
  have he : D * E^r = Ideal.span {(n : 𝓞 F)} := by
    rw [show n = a*b^r from rfl,Nat.cast_mul,Nat.cast_pow,← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow]
  have hn : 0 < n := Nat.mul_pos ha (pow_pos hb r)
  have hl : Real.log (n:ℝ) = Real.log (a:ℝ) + r*Real.log (b:ℝ) := by
    unfold n
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  rw [he,normalizedLogNorm_natCast,← hl,Real.exp_log (by positivity : (0:ℝ) < n)]
  exact ⟨hn,Ideal.subset_span (Set.mem_singleton _),rfl,rfl⟩
#print axioms guardJetDen
#print axioms guardRationalProduct
end Q484.HeightGrid
