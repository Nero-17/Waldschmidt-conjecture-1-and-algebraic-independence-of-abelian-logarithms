import JMapHeightU11Kummer
import JMapHeightU11Shear
import JMapHeightU11Readout
import JMapHeightU11Degree
import JMapHeightU11Etale
import JMapHeightU11Laurent
import JMapHeightU11Euler
import JMapHeightU11Empty
import JMapHeightU11Couple
import JMapHeightU11Trace
import JMapHeightU11Clear
import JMapHeightU11Norm
import JMapHeightU11Factors
import U11ActualEtaleInputs
import Q484.Mixed.DivisionRadical

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division NumberField CategoryTheory
open scoped CategoryTheory.MonObj NumberField Classical

def U11RadicalDivision : Prop :=
  ∀ {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (S : Finset ℕ) (_ : ∀ q ∈ S, Nat.Prime q) (d : ℕ),
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧ (∀ q ∈ S ∪ B, Nat.Prime q) ∧
      ∀ (D : IntermediateField K Ω) [NumberField D] [Normal K D] [FiniteDimensional K D]
        (N : ℕ), 0 < N → Module.finrank K D ≤ N ^ d →
        unramifiedOutside K D (S ∪ N.primeFactors) →
        (∀ z : Ω, z ^ N = 1 → z ∈ D) →
        (∀ y, N • y = 0 → ∃ x, towerPoints K D Ω E.total x = y) →
        (∃ x, N • towerPoints K D Ω E.total x =
          restrictPoints E.total (fieldPointArrow K Ω) R.1) →
        ∃ y : T → Ωˣ, (∀ i, (y i : Ω)^N = algebraMap K Ω (R.2.toMul i : K)) ∧
          let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
          letI : Algebra D F :=
            (IntermediateField.inclusion (show D ≤ F from le_sup_left)).toRingHom.toAlgebra
          ∃ _nf : NumberField F, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
            IsGalois K F ∧ IsScalarTower ℚ K F ∧ IsScalarTower ℚ D F ∧ IsGalois D F ∧
            Module.finrank K F ≤ Module.finrank K D * N ^ Fintype.card T ∧
            Module.finrank K F ≤ N ^ (d + Fintype.card T) ∧
            unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) ∧
            unramifiedOutside D F (B ∪ N.primeFactors) ∧
            Q484.Division.rootDiscr F ≤ Q484.Division.rootDiscr D * ↑(Module.finrank D F) *
              ↑(∏ q ∈ B ∪ N.primeFactors, q) ∧
            (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
              divisionBoundConstant K (S ∪ B) * (N : ℝ) ^ (d + Fintype.card T + 1) ∧
            (∃ z : T → Fˣ, (∀ i, ((z i : F) : Ω) = (y i : Ω)) ∧
              ∀ i, z i ^ N = Units.map (algebraMap K F).toMonoidHom (R.2.toMul i)) ∧
            (∃ Q : vectorPoints E T F, N • Q = vectorMarked E T R) ∧
            (∀ y, N • y = 0 → ∃ x, towerPoints K F Ω E.total x = y) ∧
            (∀ t : Ωˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F Ω).toMonoidHom u = t) ∧
            (∀ i : T, IsUnit (Polynomial.eval (y i : Ω)
              (Polynomial.derivative ((Polynomial.X : Polynomial Ω) ^ N -
                Polynomial.C (algebraMap K Ω (R.2.toMul i : K)))))) ∧
            (∀ e : Fin (Fintype.card T) ≃ T, ∀ s : Finset (Fin (Fintype.card T)),
              let tower := IntermediateField.adjoin K
                ((fun j => (y (e j) : Ω)) '' (s : Set (Fin (Fintype.card T))))
              FiniteDimensional K tower ∧ Module.finrank K tower ≤ N ^ s.card) ∧
            ∀ {I : Type} [Fintype I] (e : I → T → ℤ),
              ∃ (s : T → ℕ) (p : I → T → ℕ), (∀ i j, (p i j : ℤ) = e i j + s j) ∧
                ∀ i, (∏ j, y j ^ p i j) = (∏ j, y j ^ e i j) * (∏ j, y j ^ s j)

theorem u11RadicalDivision : U11RadicalDivision := by
  intro K Ω T _ _ _ _ _ _ _ A E R S hS d
  obtain ⟨B,hB,hSB,levels⟩ := u11ActualEtaleInputs (Ω := Ω) R.2.toMul S hS d
  refine ⟨B,hB,hSB,?_⟩
  intro D _ _ _ N hn deg un hμ hE hQ
  obtain ⟨y,hy,rest⟩ := levels D N hn deg un hμ
  let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
  have inc : D ≤ F := le_sup_left
  letI : Algebra D F := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  obtain ⟨nf,fd,normal,hDF,gal,kt,dt,dg,rel,hd,_,model,fw,ur,rd,_,z,hz,hpow⟩ := rest
  letI : NumberField F := nf
  letI : IsGalois K F := gal
  letI : IsScalarTower ℚ K F := kt
  obtain ⟨outside,discr⟩ := u11_etale_bound K F S B N (d + Fintype.card T)
    hn hS hB hd model fw
  obtain ⟨div,tor,mu⟩ := division_over_radical E R hDF N hE hμ hQ z hpow
  refine ⟨y,hy,nf,fd,normal,hDF,gal,kt,dt,dg,rel,hd,outside,ur,rd,discr,
    ⟨z,hz,hpow⟩,div,tor,mu,?_,?_,?_⟩
  · have unitN : IsUnit (N : Ω) := by
      rw [← map_natCast (algebraMap K Ω)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne' : (N : K) ≠ 0)).map (algebraMap K Ω)
    exact u11_good_radicals N hn unitN (fun i => algebraMap K Ω (R.2.toMul i : K))
      (fun i => (y i : Ω)) (fun i => (R.2.toMul i).isUnit.map (algebraMap K Ω)) hy
  · intro e s
    exact (u11Degree hn (fun j => (R.2.toMul (e j) : K)) (fun j => (y (e j) : Ω))
      (fun j => hy (e j))).1 s
  · intro I _ e
    exact Q484.Sampling.u11Laurent e y
end Q484.Mixed

namespace Q484.Readout
open Matrix Q484.Main

def U11FixedShear : Prop :=
  ∀ {G A ι : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [Fintype ι] [DecidableEq ι] {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]
    (hd : ℓ ∣ N) {Q R : A}
    (hQ : N • Q = R) (hR : ∀ σ : G, σ • R = R)
    (label : (ι → ZMod N) →+ A) (smallLabel : (ι → ZMod ℓ) →+ A)
    (hsurj : ∀ t : A, N • t = 0 → ∃ v, label v = t)
    (hinj : Function.Injective smallLabel)
    (hbasis : ∀ a : ι → ℕ, (N / ℓ) • label (fun i => (a i : ZMod N)) =
      smallLabel (fun i => (a i : ZMod ℓ)))
    (horbit : ∀ P : A, ℓ • P = R → ∀ t : A, ℓ • t = 0 →
      ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧ σ • P = P + t),
    ∀ u : ι → ZMod ℓ, ∃ σ : G, (∀ y : A, N • y = 0 → σ • y = y) ∧
      ∃ v : ι → ZMod N, σ • Q - Q = label v ∧
        (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u ∧
        ℓ • ((N / ℓ) • Q) = R ∧ N • (σ • Q) = R ∧
        ∀ (j : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N),
          σ • (j • Q + label w) = j • Q + label (w + j • v) ∧
          (∀ i, σ • label (S i) = label (S i)) ∧
          residueRow hd j (w + j • v) S = coordinateShear u (residueRow hd j w S) ∧
          ∀ (k : ℕ) (b : ι → ℤ), (∀ i, (b i : ZMod ℓ) = u i) →
            (intTensorShear k b).map (Int.castRingHom (ZMod ℓ)) *ᵥ
              pureCoordinates k (residueRow hd j w S) =
              pureCoordinates k (residueRow hd j (w + j • v) S)

theorem u11FixedShear : U11FixedShear := by
  intro G A ι _ _ _ _ _ N ℓ _ _ hd Q R hQ hR label smallLabel hsurj hinj hbasis horbit u
  obtain ⟨σ,fixed,v,hv,red,down,up,rows⟩ := u11_fixed_root_rows hd hQ hR label
    smallLabel hsurj hinj hbasis horbit u
  refine ⟨σ,fixed,v,hv,red,down,up,?_⟩
  intro j w S
  exact ⟨(rows j w S).1,(rows j w S).2,
    (u11_original_shear hd σ Q label v fixed hv u red j w S).2.2⟩
end Q484.Readout

namespace Q484.Quant
open MvPolynomial

/-- The receiving bound precedes the varying polynomial. The polynomial
evaluated here is the integer norm of the very same cleared polynomial. -/
def U11UniformNorm : Prop :=
  ∀ {ι K L : Type} [Fintype ι] [Field K] [CharZero K] [FiniteDimensional ℚ K]
    [NormedField L] [CharZero L] [IsAlgClosure ℚ L] [IsUltrametricDist L]
    [Fintype (K →ₐ[ℚ] L)] (ec : L →+* ℂ) (l : ι → L) (r : ℕ),
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (d : ℕ), Module.finrank ℚ K ≤ d →
      ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
      ∃ (D : ℕ) (q : MvPolynomial ι ℤ), D ≠ 0 ∧ q ≠ 0 ∧ q.totalDegree ≤ d * r ∧
        (∀ m, |(q.coeff m : ℝ)| ≤ H ^ normHeightExponent (Fintype.card ι) r d) ∧
        MvPolynomial.map (algebraMap ℤ L) q =
          ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (C (D : K) * f) ∧
        ∀ τ : K →ₐ[ℚ] L, ‖eval l (MvPolynomial.map (algebraMap ℤ L) q)‖ ≤
          ‖eval l (MvPolynomial.map τ.toRingHom (C (D : K) * f))‖ *
          B ^ (Fintype.card (K →ₐ[ℚ] L) - 1)

theorem u11UniformNorm : U11UniformNorm := by
  intro ι K L _ _ _ _ _ _ _ _ _ ec l r
  obtain ⟨B,hB,other⟩ := u11_other_factors (K := K) l r
  refine ⟨B,hB,?_⟩
  intro d hd f H hf hr hH hw
  have hcard : Fintype.card (K →ₐ[ℚ] L) ≤ d := by
    letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed ℚ K L]
    exact (Field.finSepDegree_le_finrank ℚ K).trans hd
  obtain ⟨D,hD,hg,hdeg,hi,hbound⟩ := clearForNorm f hf hr hH hw
  let g := C (D : K) * f
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L) g hg hi hd hdeg
  refine ⟨D,q,hD,hq,hqd,?_,hmap,?_⟩
  · intro m
    rw [← conjugateProduct_coeff_abs ec q g hmap m]
    exact hbound (fun σ : K →ₐ[ℚ] L => ec.comp σ.toRingHom) hcard m
  · intro τ
    rw [hmap]
    simpa only [Finset.card_univ] using other g hdeg hi Finset.univ τ (Finset.mem_univ τ)
end Q484.Quant

namespace Q484.Readout
open MvPolynomial Q484.Quant
def U11Readout : Prop :=
  ∀ {ι K L M : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] [FiniteDimensional ℚ K]
    [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
    [Field M] [CharZero M] (e : L →ₐ[ℚ] M) (σ : K →ₐ[ℚ] L)
    (l : ι → M) (f : MvPolynomial ι K) (hf : f ≠ 0)
    (hl : eval l (MvPolynomial.map (e.comp σ).toRingHom f) = 0),
    ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧
      MvPolynomial.map (algebraMap ℚ L) q =
        ∏ ρ : K →ₐ[ℚ] L, MvPolynomial.map ρ.toRingHom f ∧
      q^2 ≠ 0 ∧ aeval l (q^2) = 0 ∧
      let r := (q^2).totalDegree
      2 ≤ r ∧
      ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
        ∀ (τ : ℂ) (U : Matrix ι ι ℂ), U.det ≠ 0 →
          U.det ^ r ≠ 0 ∧ ∀ z : ι → ℂ,
            rationalFunctional ℂ c (pureCoordinates _ (periodVector τ U z)) =
              U.det ^ r * aeval z (q^2)
end Q484.Readout

namespace Q484.Mixed
open scoped BigOperators
def U11EmptyAbelian : Prop :=
  ∀ {I T K L : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] [IsEmpty I] (x : I → L) (y : T → L)
    (Ω : Matrix I I L) (τ : L) (a : I → L) (b : T → L),
    (AlgebraicIndependent K (Sum.elim x y) ↔ AlgebraicIndependent K y) ∧
    period (T := T) Ω τ = τ • (1 : Matrix (I ⊕ T) (I ⊕ T) L) ∧
    (∏ i, a i) * (∏ t, b t) = ∏ t, b t
end Q484.Mixed

namespace Q484.Mixed
open scoped BigOperators
def U11EmptyTorus : Prop :=
  ∀ {I T K L : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] [IsEmpty T] (x : I → L) (y : T → L)
    (Ω : Matrix I I L) (τ : L) (a : I → L) (b : T → L),
    (AlgebraicIndependent K (Sum.elim x y) ↔ AlgebraicIndependent K x) ∧
    (∀ i j : I, period (T := T) Ω τ (.inl i) (.inl j) = Ω i j) ∧
    (∏ i, a i) * (∏ t, b t) = ∏ i, a i
end Q484.Mixed

namespace Q484.Sampling

def U11Euler : Prop :=
  ∀ {K I : Type} [NormedField K] [IsUltrametricDist K]
    (exponent : I → ℤ) (a : I → K) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (h : ∀ i, ‖a i‖ * w i ≤ C) (J : ℕ),
    let E : (I → K) → (I → K) := fun b i => (exponent i : K) * b i
    ∀ n < J, ∀ i, E^[n] a i = (exponent i : K)^n * a i ∧
      ‖E^[n] a i‖ * w i ≤ C ∧ (a i = 0 → E^[n] a i = 0)
end Q484.Sampling

namespace Q484.Tensor
open MvPolynomial
open scoped Classical
def U11Couple : Prop :=
  ∀ {F K I Node : Type} [Field F] [NormedField K]
    [Fintype I] [DecidableEq I] [Fintype Node] {k d : ℕ}
    (σ : F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (ff pp : Matrix I I F) (fc : (Fin k → Fin d) → Matrix I I F)
    (cut : ℕ) (h : Node → (Fin k → Fin d) → F)
    {B P D E : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hff : ∀ i j, ‖σ (ff i j)‖ ≤ B) (hpp : ∀ i j, ‖σ (pp i j)‖ ≤ P)
    (hfc : ∀ t i j, ‖σ (fc t i j)‖ ≤ D)
    (hfac : ∀ n : ℕ, n < cut → ‖σ ((n.factorial : F)⁻¹)‖ ≤ E),
    let H := ∑ u, ∑ t, ‖σ (h u t)‖
    (∀ u t, ‖σ (h u t)‖ ≤ H) ∧
    ∀ u i j, ‖σ (eval (h u) (couplingPolynomial ff pp fc cut i j))‖ ≤
      B * (E * (max 1 (max P (H * D))) ^ (cut - 1))
end Q484.Tensor

namespace Q484.Sampling
open Matrix
def U11Trace : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [NormedField K]
    (A A' : Matrix I J K) (B B' : Matrix J I K)
    (a b ε δ : ℝ) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ j i, ‖B' j i‖ ≤ b)
    (hAA : ∀ i j, ‖A' i j - A i j‖ ≤ ε)
    (hBB : ∀ j i, ‖B' j i - B j i‖ ≤ δ),
    ‖(A' * B').trace - (A * B).trace‖ ≤
      (Fintype.card I : ℝ) * (Fintype.card J * (ε * b + a * δ))
end Q484.Sampling

namespace Q484.Sampling
open scoped BigOperators
open NumberField
def U11Clear : Prop :=
  ∀ {K I : Type} [Field K] [NumberField K]
    (a : I → K) (D : ℕ) (hD : 0 < D) (T : ℕ)
    (integral : ∀ i, IsIntegral ℤ ((D : K) * a i))
    (H : ℝ) (hH : 1 ≤ H)
    (bound : ∀ (σ : K →+* ℂ) i, ‖σ (a i)‖ ≤ H)
    (S : Finset (K →+* ℂ)) (size : S.card ≤ Module.finrank ℚ K),
    (∀ i, IsIntegral ℤ (((D : K) * a i)^T)) ∧
    ∀ i, ∑ σ ∈ S, Real.log (max 1 ‖σ (((D : K) * a i)^T)‖) ≤
      (Module.finrank ℚ K : ℝ) * (T * (Real.log D + Real.log H))
end Q484.Sampling

namespace Q484.Quant
open MvPolynomial
def U11Norm : Prop :=
  ∀ {ι K L : Type} [Fintype ι] [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Field L] [CharZero L] [IsAlgClosure ℚ L]
    [Fintype (K →ₐ[ℚ] L)] (ec : L →+* ℂ) {d r : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (f : MvPolynomial ι K) (H : ℝ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) (hH : 2 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d),
    ∃ (D : ℕ) (q : MvPolynomial ι ℤ), D ≠ 0 ∧ q ≠ 0 ∧ q.totalDegree ≤ d * r ∧
      (∀ m, |(q.coeff m : ℝ)| ≤ H ^ (normHeightExponent (Fintype.card ι) r d)) ∧
      MvPolynomial.map (algebraMap ℤ L) q =
        ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom (C (D : K) * f) ∧
      ∀ {M : Type} [Field M] (e : L →+* M) (l : ι → M),
        eval l (MvPolynomial.map (algebraMap ℤ M) q) =
          ∏ σ : K →ₐ[ℚ] L, eval l (MvPolynomial.map (e.comp σ.toRingHom) (C (D : K) * f))
end Q484.Quant

namespace Q484.Quant
open MvPolynomial Finset
def U11Factors : Prop :=
  ∀ {ι K L : Type} [Fintype ι] [Field K] [CharZero K]
    [NormedField L] [CharZero L] [IsUltrametricDist L]
    (l : ι → L) (r : ℕ),
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (f : MvPolynomial ι K), f.totalDegree ≤ r →
      (∀ m, IsIntegral ℤ (f.coeff m)) →
      ∀ (s : Finset (K →ₐ[ℚ] L)) (τ : K →ₐ[ℚ] L), τ ∈ s →
        ‖eval l (∏ σ ∈ s, MvPolynomial.map σ.toRingHom f)‖ ≤
          ‖eval l (MvPolynomial.map τ.toRingHom f)‖ * B ^ (s.card - 1)
end Q484.Quant

namespace Q484.Sampling

def U11Laurent : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [CommGroup K]
    (e : I → J → ℤ) (y : J → K),
    ∃ (s : J → ℕ) (p : I → J → ℕ), (∀ i j, (p i j : ℤ) = e i j + s j) ∧
      ∀ i, (∏ j, y j ^ p i j) = (∏ j, y j ^ e i j) * (∏ j, y j ^ s j)
end Q484.Sampling

namespace Q484.Mixed
open Q484.Readout Q484.Sampling Q484.Tensor Q484.Quant

/-- Fixed division data and readout for the all-primes criterion. -/
structure U11N12Inputs : Prop where
  division : U11RadicalDivision
  shear : U11FixedShear
  readout : U11Readout
  emptyAbelian : U11EmptyAbelian
  emptyTorus : U11EmptyTorus

/-- Estimates for the varying tensor and coefficient field, before invoking
a one-place comparison. The last field uses one norm polynomial throughout. -/
structure U11N11Inputs : Prop where
  laurent : U11Laurent
  euler : U11Euler
  coupling : U11Couple
  trace : U11Trace
  clearing : U11Clear
  norm : U11Norm
  factors : U11Factors
  uniformNorm : U11UniformNorm

theorem u11Join : U11N12Inputs ∧ U11N11Inputs := by
  refine ⟨⟨u11RadicalDivision, u11FixedShear, @u11_readout, ?_, ?_⟩, ⟨@u11Laurent, @u11Euler, @u11Couple, @u11Trace, @u11Clear,
      @u11_norm, @u11_other_factors, u11UniformNorm⟩⟩
  · intro I T K L _ _ _ _ _ _ _ _ x y Ω τ a b
    exact u11_empty_abelian (K := K) x y Ω τ a b
  · intro I T K L _ _ _ _ _ _ _ _ x y Ω τ a b
    exact u11_empty_torus (K := K) x y Ω τ a b

#print axioms u11RadicalDivision
#print axioms u11FixedShear
#print axioms u11UniformNorm
#print axioms u11Join
end Q484.Mixed
