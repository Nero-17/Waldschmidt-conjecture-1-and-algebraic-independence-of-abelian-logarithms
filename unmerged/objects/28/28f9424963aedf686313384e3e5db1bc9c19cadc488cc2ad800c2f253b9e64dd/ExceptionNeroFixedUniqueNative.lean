import Q484.Crystal.ExceptionNeroRealizationSourceSingle
import Q484.Crystal.ExceptionNeroRealizationSourceProduct
import Q484.Crystal.ExceptionNeroRealizationSourceFactors
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem fixedUniqueNative {K L I X : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [Fintype X]
    {A : AbelianVariety K} (E : VectorExtension A)
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (f : fieldRows A.variety L ≃+ (∀ a, Point ((W a).baseChange L)))
    (hf : ∀ (gal : L ≃ₐ[K] L) x a, f (gal • x) a = gal • f x a)
    (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (good : ∀ a, ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField
        (markedStabilizer K L n (0 : Point ((W a).baseChange L))) →
        unramifiedOutside K D (S ∪ n.primeFactors))
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (expE : (X → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    (imag : K) (himag : imag^2 = -1) :
    let d := Fintype.card X ^ 2 + Fintype.card X + 1
    ∃ F : ℕ → IntermediateField K L, ∃ _nf : ∀ r, NumberField (F r),
      ∃ _fin : ∀ r, FiniteDimensional K (F r), ∃ _norm : ∀ r, Normal K (F r),
      ∃ i : K, i ^ 2 = -1 ∧ ∀ᶠ r in atTop,
        m r ^ k ≠ 0 ∧
        (∀ gal : L ≃ₐ[K] L, gal.restrictNormal (F r) = 1 →
          ∀ a, ∀ x : killedBy (4900 * m r ^ k) (Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*(d+1)+1) ∧
        ∃ emb : F r →ₐ[K] ℂ, (∀ x : F r, emb x = algebraMap L ℂ (x : L)) ∧
          emb (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (m r ^ k)], ∃ ζ : F r, emb ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
            ζ ^ (m r ^ k) = 1 := by
  intro d
  obtain ⟨incl,inj,eqv⟩ := sourceFactors f hf
  have hgood : milneMarkedField (A := A) L (E.project _ (0 : E.points)) S := by
    rw [map_zero]
    exact sourceSingleUnramified f hf S good
  have hn : ∀ᶠ r in atTop, 0 < m r ^ k :=
    (scale.m_top.eventually (eventually_gt_atTop 0)).mono fun _ hr => pow_pos hr _
  have hN : ∀ᶠ r in atTop, 0 < 4900 * m r ^ k :=
    hn.mono fun _ hr => Nat.mul_pos (by decide) hr
  obtain ⟨B,_,F,nf,fin,norm,Q,hQ⟩ :=
    bounded_division_sequence L E 0 milne S hS hgood hFW expE onto ker
      (fun r => 4900 * m r ^ k) hN
  letI : ∀ r, NumberField (F r) := nf
  letI : ∀ r, Normal K (F r) := norm
  obtain ⟨i,hi,hF⟩ := oriented_division (L := L) ⟨imag,himag⟩
  refine ⟨F,nf,fin,norm,i,hi,?_⟩
  have grow : Tendsto (fun r => (m r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.m_top
  filter_upwards [hn,hN,hQ,grow.eventually (eventually_ge_atTop
    (divisionBoundConstant K B * (4900 : ℝ) ^ (d+1)))] with r hr hp hq hc
  obtain ⟨emb,hemb,hor,hζ⟩ := hF (F r)
  let τ : F r →ₐ[K] ℂ := {
    toRingHom := emb.toRingHom
    commutes' := fun x => (hemb (algebraMap K (F r) x)).trans
      (IsScalarTower.algebraMap_apply K L ℂ x).symm }
  refine ⟨hr.ne',sourceTowerFixed E incl inj eqv (F r) hp hq.2.2.2.2.1,
    hq.2.2.1.trans ?_,τ,hemb,hor,?_⟩
  · change divisionBoundConstant K B * ((↑(4900 * m r ^ k : ℕ) : ℝ) ^ (d+1)) ≤ _
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_pow,← mul_assoc,
      pow_succ _ (k*(d+1)),pow_mul,mul_comm _ (m r : ℝ)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · intro inst
    apply hζ (m r ^ k)
    intro t ht
    apply hq.2.2.2.2.2 t
    rw [mul_comm (4900 : ℕ),pow_mul,ht,one_pow]

#print axioms fixedUniqueNative
end Q484.Crystal.NeroFirstCopy
