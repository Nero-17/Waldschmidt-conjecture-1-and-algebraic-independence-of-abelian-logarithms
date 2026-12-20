import Q484.HeightFull.MarkedUnitLiftOrbit
import Q484.HeightFull.MarkedUnitReceive
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2400000
variable {K C : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup C]
    {g₂ g₃ : K}

open Q484.Height.MarkedProjection
open Q484.Crystal NumberField
theorem markedLiftAway {I : Type} [LinearOrder I] [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (E : SigmaExtension (markedShort g₂ g₃).Point K)
    (q : ∀ i, J i → (markedShort g₂ g₃).Point)
    (win : ∀ i, J i → Fin 3 → (markedShort g₂ g₃).Point)
    (H₀ : Type) [AddCommGroup H₀] (φ₀ : H₀ →+ (markedShort g₂ g₃).Point)
    (T₀ : ∀ i, J i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    (D₀ : ℝ) :
    let Y₀ : ∀ i k, E.Point (q i k) := fun i k => ⟨φ₀ (pr₀ i k (x₀ i k)),
      Additive.ofMul (markedCoordinate (pr₀ i k) (κ₀ i k) (s₀ i k) (hs₀ i k) (x₀ i k))⟩
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (v : FinitePlace F),
      let σ := algebraMap K F
      let j := markedMapPoint σ g₂ g₃
      let B := (markedShort (σ g₂) (σ g₃)).Point
      ∀ (D : SigmaExtension B F),
      (∀ i k (P : D.Point (j (q i k))) (N m : ℕ), 0 < N → m ≤ N →
        N • P = m • (⟨j (Y₀ i k).base, Additive.ofMul (Units.map σ.toMonoidHom
          (Y₀ i k).value.toMul)⟩ : D.Point (j (q i k))) →
        P.base ≠ 0 → P.base ≠ j (q i k) → P.base ≠ -(j (q i k)) →
        ∀ (M : ℕ), 0 < M →
        (∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k), P.base+w ≠ 0 →
          v (markedX (P.base+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) →
        Real.log (max 1 (max (v (P.value.toMul : F)) (v ((P.value.toMul : F)⁻¹)))) ≤
          66*D₀+14*Real.log ((v ((M*N:ℕ):F))⁻¹)) →
      ∀ (U H : Type) [AddCommGroup U] [AddCommGroup H] (φ : H →+ B),
      Function.Injective φ →
      ∀ (r : ∀ i, J i → H) (T : ∀ i, J i → Type) [∀ i k, AddCommGroup (T i k)]
        (pr : ∀ i k, T i k →+ H) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
        (s : ∀ i k, H → T i k) (hs : ∀ i k a, pr i k (s i k a) = a)
        (lift : ∀ i k, U →+ T i k)
        (basePt : U → I → H),
      (∀ i k z, pr i k (lift i k z) = basePt z i) →
      (∀ i k a b, κ i k ⟨s i k a + s i k b - s i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (r i k))) →
      (∀ i k, φ (r i k) = j (q i k)) →
      ∀ (p x : U) (N n : ℕ) [NeZero N] (basis : killedBy N U ≃+ TorsionCoords I N)
        (β : killedBy N H ≃+ ZMod N × ZMod N) (f : Col I (PairIndex I) ≃ Fin n),
      N • x = p →
      ∀ (e : H₀ →+ H) (t : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (e a) = j (φ₀ a)) →
      (∀ i k, t i k (x₀ i k) = lift i k p) →
      (∀ i k a, e (pr₀ i k a) = pr i k (t i k a)) →
      (∀ i k u, t i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map σ.toMonoidHom u))).val) →
      (∀ i k, t i k (s₀ i k (pr₀ i k (x₀ i k))) = s i k (e (pr₀ i k (x₀ i k)))) →
      ∀ y : Multiplicative (Fin n → ZMod N),
      let row := hpOrbitInput x basis β f.symm y
      let tor := hpMarkedTor pr κ s hs (fun i k => lift i k) row.1 row.2.1 row.2.2
      Good (combined (basePt row.2.1) row.2.2) (marks r) →
      ∀ (M : ℕ), 0 < M →
      (∀ i k, ∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k),
        φ (basePt row.2.1 i)+w ≠ 0 → v (markedX (φ (basePt row.2.1 i)+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) →
      ∀ i k, Real.log (max 1 (max (v (tor i k)) (v ((tor i k)⁻¹)))) ≤
        66*D₀+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
  intro Y₀ F _ _ _ v σ j B D works U H _ _ φ inj r T instT pr κ s hs lift basePt
    hl hμ he p x N n _ basis β f div e t ec tx tp tk ts y row tor good M hM last
  letI := instT
  rintro (i|a) k
  · change J i at k
    letI : AddCommGroup (T i k) := instT i k
    let ψ := D.sectionLift (φ (r i k)) (pr i k) (κ i k) (s i k) (hs i k) φ (hμ i k)
    let m := (columnSplit I N (y.toAdd ∘ f)).1.1.val
    have hx : N • ψ (lift i k row.2.1) = m • ψ (lift i k p) :=
      markedUnitOrbitMultiple x basis β f p div (ψ.comp (lift i k)) y
    have hbase : (ψ (lift i k p)).base = j (Y₀ i k).base := by
      change φ (pr i k (lift i k p)) = j (φ₀ (pr₀ i k (x₀ i k)))
      rw [← tx,← tp,ec]
    have hv : (ψ (lift i k p)).value.toMul = Units.map σ.toMonoidHom (Y₀ i k).value.toMul := by
      rw [← tx]
      exact markedCoordinate_baseChange (pr₀ i k) (κ₀ i k) (s₀ i k) (hs₀ i k)
        (pr i k) (κ i k) (s i k) (hs i k) σ e (t i k) (tk i k) (x₀ i k) (tp i k _) (ts i k)
    have aux (z : B) (hz : z = j (q i k)) :
        ∀ (P : D.Point z) (N m : ℕ), 0 < N → m ≤ N →
        N • P = m • (⟨j (Y₀ i k).base, Additive.ofMul (Units.map σ.toMonoidHom
          (Y₀ i k).value.toMul)⟩ : D.Point z) →
        P.base ≠ 0 → P.base ≠ z → P.base ≠ -z →
        ∀ (M : ℕ), 0 < M →
        (∀ w ∈ slopeWindow z (j ∘ win i k), P.base+w ≠ 0 →
          v (markedX (P.base+w)) ≤ ((v (M:F))⁻¹)^2 * ((v (N:F))⁻¹)^2) →
        Real.log (max 1 (max (v (P.value.toMul : F)) (v ((P.value.toMul : F)⁻¹)))) ≤
          66*D₀+14*Real.log ((v ((M*N:ℕ):F))⁻¹) := by
      subst z
      exact works i k
    have hw := aux _ (he i k)
    have hg := ((combined_good _ _ _).mp good).1 i
    have hb : (ψ (lift i k row.2.1)).base = φ (basePt row.2.1 i) := congrArg φ (hl i k _)
    have eq : tor (.inl i) k = ((ψ (lift i k row.2.1)).value.toMul : F) := by
      apply congrArg (fun a : Fˣ => (a : F))
      apply hpSigmaTorValue D φ (r i k) (pr i k) (κ i k) (s i k) (hs i k)
        ψ (fun _ => rfl)
      · intro a
        have hker := D.sectionLift_kernel (φ (r i k)) (pr i k) (κ i k) (s i k) (hs i k) φ
          (hμ i k) ((κ i k).symm a)
        rw [AddEquiv.apply_symm_apply] at hker
        exact hker
      · exact D.sectionLift_section _ _ _ _ _ _ (hμ i k) _
    rw [eq]
    refine hw _ N m (NeZero.pos N) (ZMod.val_lt _).le ?_ ?_ ?_ ?_ M hM ?_
    · rw [hx]
      apply congrArg (fun a : D.Point (φ (r i k)) => m • a)
      exact SigmaExtension.Point.ext hbase (Additive.toMul.injective hv)
    · rw [hb,← map_zero φ]
      exact inj.ne hg.1
    · rw [hb]
      exact inj.ne (hg.2 k).1
    · rw [hb,← map_neg]
      exact inj.ne (hg.2 k).2
    · rw [hb,he i k]
      exact last i k
  · exact Empty.elim k

#print axioms markedLiftAway
end Q484.HeightFull


