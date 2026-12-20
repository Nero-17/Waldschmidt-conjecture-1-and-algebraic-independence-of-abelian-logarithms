import Q484.MixedSlots.ThreeShiftLocalHitN7
import Q484.MixedSlots.ThreeShiftScaleSampleN6
import Q484.Crystal.ExceptionNeroRealizationSourceSlotSelected
import Q484.MixedSlots.ThreeShiftSlotFeesN7
import Q484.Crystal.ExceptionNeroRealizationSourceBallSelected
import Q484.Crystal.ExceptionNeroRealizationSourceOpenSelected
import Q484.OneEquation.LayerBall
import Q484.Crystal.ExceptionNeroRealizationSourceModelSelected
import Q484.Crystal.ExceptionNeroRealizationSourcePlaces
import Q484.MixedSlots.ThreeGridPlainSelectedN6
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open CategoryTheory.Limits


open Q484.MixedSlots Q484.CrystalFull MvPolynomial
open scoped Classical
attribute [local instance] primeFact
open Q484.Main Q484.General
open NumberField
open Q484.Smooth Q484.QuantTheta
attribute [local instance] jetAdditive
noncomputable def sourceLocalAt (m k d c : ℕ) (r b : ℝ) [NeZero (m^k)] : Prop :=
  ∀ {B V W : Type} [Nonempty B]
    (slot : B → Fin 2 ↪ Fin d) {C u H : ℝ}
    {L : Type} [Fintype L] (hc : Fintype.card L ≤ c)
    (proj : L → B)
    {E : V ⊕ W → L → Type} [∀ v l, AddCommGroup (E v l)]
    (read : ∀ v l, (Fin 2 → ZMod (m^k)) →+ E v l)
    (inj : ∀ v l, Function.Injective (read v l))
    (hit : ∀ v l, E v l → Prop)
    (sep : ∀ v l y z, hit v l y → hit v l z →
      (m^k) • (y-z) = 0 → y = z)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C),
    let excluded := fun v => Finset.univ.filter fun y : (Multiplicative (Fin d → ZMod (m^k))) =>
      ∃ l, hit v l (read v l (threeShiftSlotProjN7 slot (proj l) y))
    let exc := fun v : V => excluded (.inl v)
    let bad := fun w : W => excluded (.inr w)
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)

theorem sourceLocalSelectedN7 {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    [∀ a, (W a).IsElliptic]
    (openModel : ∀ a, ∃ U : (Spec (.of (𝓞 K))).Opens,
      (basePrimes U : Set (PrimeSpectrum (𝓞 K))).Nonempty ∧
      ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.adjoin K (sourceTorsionCoords (L := L) (W a) n) →
      ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          let := Localization.AtPrime.algebraOfLiesOver v w
          Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w))
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    (imag : K) (himag : imag^2 = -1)
    {J : Type} [DecidableEq I] [Fintype I] [Fintype J] {d₀ : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

(hB : ∀ a, (B a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (poly : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (poly i j) = den • sourceT w first e B i j)
    {src : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (src i) L)
    (c : ∀ a, CurveBetti (W a) L)
    (q : ∀ a : I × Fin 4, WeierstrassCurve.Affine.Point ((src (some a.1)).baseChange L) →+ WeierstrassCurve.Affine.Point ((W a).baseChange L))
    (hq : ∀ a (aut₀ : L ≃ₐ[K] L) x, q a (aut₀ • x) = aut₀ • q a x)
    (mult : I × Fin 4 → ℕ) (hm : ∀ a, 0 < mult a) (mat : I × Fin 4 → Mat2 ℤ)
    (hscale : ∀ a, (mat a).map (Int.castRingHom ℚ) = (mult a : ℚ) • B a)
    (α : I × Fin 4 → ℂ)
    (hexp : ∀ (a : I × Fin 4) x z, complexPointEmbedding (src (some a.1)) L x = (b (some a.1)).exp z →
      complexPointEmbedding (W a) L (q a x) = (c a).exp (α a*z))
    (hΛ : ∀ a : I × Fin 4, ∀ x y : ℤ, α a * (b (some a.1)).Λ (x,y) =
      (c a).Λ (mat a 0 0*x + mat a 0 1*y, mat a 1 0*x + mat a 1 1*y))
    {κ : Type} [Fintype κ] [DecidableEq κ] (mark : κ) (dir : κ → ℂ)
    (initial : Set (κ → ℤ)) (bn dn : ℕ) (hb : 0 < bn) (j aux : ℕ → ℕ)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt mark dir initial k 3 bn dn r (j r) (aux r)
      (primeWindowSet (window bn r (j r))))
    (eq : ∀ r, m r = sampledIndex (Q484.General.stageSystem dir initial dn (level bn dn) (cutoff bn)
      r (j r)) (primeWindowSet (window bn r (j r))) (aux r))
    (good : ∀ᶠ p : Nat.Primes in cofinite, GoodPlace b p) (count : ℕ) :
    let pool := fun r => primeWindowSet (window bn r (j r))
    let d := 1 + 4 * Fintype.card (I × Fin 4)
    ∃ F : ℕ → IntermediateField K L, ∃ _nf : ∀ r, NumberField (F r),
      ∃ _fin : ∀ r, FiniteDimensional K (F r), ∃ _norm : ∀ r, Normal K (F r),
      ∃ i : K, i ^ 2 = -1 ∧ (∀ᶠ r in atTop,        m r ^ k ≠ 0 ∧
        (∀ gal : L ≃ₐ[K] L, gal.restrictNormal (F r) = 1 →
          ∀ a, ∀ x : killedBy (m r ^ k) (WeierstrassCurve.Affine.Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*(d+1)+1) ∧
        (∀ w : ℝ, 0 ≤ w → Q484.Local.ballThreshold (F r) ≤ (m r : ℝ) * smoothR (m r)^w) ∧
        (∀ [NeZero (m r ^ k)], sourceLocalAt (m r) k d₀ count (smoothR (m r)) (Q484.Local.ballThreshold (F r))) ∧
        ∃ emb : F r →ₐ[K] ℂ, (∀ x : F r, emb x = algebraMap L ℂ (x : L)) ∧
          emb (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (m r ^ k)], ∃ ζ : F r, emb ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
            ζ ^ (m r ^ k) = 1) ∧
    ∃ U : ∀ r, (F r ≃ₐ[K] F r) →* (Matrix (Fin d₀) (Fin d₀) (ZMod (m r ^ k)))ˣ,
      (∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] (aut₀ : L ≃ₐ[K] L), (U r (aut₀.restrictNormal (F r))).val =
        physical w first (fun a => (c a).finiteMatrix (m r ^ k) (NeZero.ne (m r ^ k)) aut₀) e) ∧
      ∀ u : I × Fin 5 → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(pool r),
        ((poly.map (MvPolynomial.eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (aut₀ : F r ≃ₐ[K] F r) (V : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (t : ZMod p.val),
          (poly.map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val)) = t • V ∧
          ∀ v, (if h : p.val ∣ m r ^ k then threeShiftRho (U r) h k else 1) aut₀ v = (Q484.General.tensorMatrix k V).mulVec v := by
  intro pool d
  obtain ⟨F,nf,fin,norm,i,hi,ht,rest⟩ := sourceSlotSelectedN7 (W := W) openModel hFW scale k
    imag himag w first e B hB den hden poly h b c q hq mult hm mat hscale α hexp hΛ
    mark dir initial bn dn hb j aux sel eq good count
  refine ⟨F,nf,fin,norm,i,hi,?_,rest⟩
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le first.val) first.isLt
  filter_upwards [ht, threeShiftScaleSampleN6 scale hk (d:=1) (by decide)] with r hr size
  refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,?_,hr.2.2.2.2.2⟩
  intro nz B₁ V W₁ ne slot C u H L₁ ft card proj E add read inj hit sep hC hu hH
  intro excluded exc bad
  let test := fun v l (y : Multiplicative (Fin d₀ → ZMod (m r ^ k))) => hit v l (read v l (threeShiftSlotProjN7 slot (proj l) y))
  refine hr.2.2.2.2.1 slot size.1 exc bad card proj test ?_ ?_ hC hu hH
  · intro v y hy
    cases v with
    | inl v => exact (Finset.mem_filter.mp hy).2
    | inr w => exact (Finset.mem_filter.mp hy).2
  · intro v l y z hy hz
    apply inj v l
    apply sep v l _ _ hy hz
    rw [← map_sub, ← map_nsmul]
    suffices h : (m r ^ k) • (threeShiftSlotProjN7 slot (proj l) y - threeShiftSlotProjN7 slot (proj l) z) = 0 by
      rw [h,map_zero]
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),zero_mul]
    rfl

#print axioms sourceLocalSelectedN7
end Q484.Crystal.NeroFirstCopy


