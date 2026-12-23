import JMapSevenN7FullChartFlat
import JMapSevenN7ChartTensorKernel

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem n7PrincipalContract {R S : Type} [CommRing R] [CommRing S]
    (α : R →+* S) (inj : Function.Injective α) (t z : R)
    (unit : IsUnit (α t))
    (den : ∀ y : S, ∃ (n : ℕ) (b : R), α b = α t ^ n * y) :
    JPGeoSatIdeal t (Ideal.span (Set.range fun _ : Unit => z)) =
      Ideal.comap α (Ideal.span {α z}) := by
  rw [Set.range_const]
  apply Ideal.ext
  intro x
  rw [Ideal.mem_comap,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨n,hn⟩
    apply (unit.pow n).dvd_mul_left.mp
    rw [← map_pow,← map_mul]
    exact map_dvd α (Ideal.mem_span_singleton.mp hn)
  · rintro ⟨y,hy⟩
    obtain ⟨n,b,hb⟩ := den y
    refine ⟨n,Ideal.mem_span_singleton.mpr ⟨b,inj ?_⟩⟩
    rw [map_mul,map_pow,hy,map_mul,hb,mul_left_comm]

private theorem n7DenomAdd {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (a : S) (ha : f t = a) (p q : S)
    (hp : ∃ (n : ℕ) (b : R), f b = a ^ n * p)
    (hq : ∃ (n : ℕ) (b : R), f b = a ^ n * q) :
    ∃ (n : ℕ) (b : R), f b = a ^ n * (p + q) := by
  obtain ⟨n,b,hb⟩ := hp
  obtain ⟨m,c,hc⟩ := hq
  refine ⟨n+m,t^m*b + t^n*c,?_⟩
  rw [map_add f,map_mul f,map_mul f,map_pow f,map_pow f,ha,hb,hc,pow_add]
  rw [mul_add,← mul_assoc,← mul_assoc,mul_comm (a^m)]

private theorem n7PolyDenom {O F I : Type} [CommRing O] [Field F]
    (u : O →+* F) (π : O)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x)
    (q : MvPolynomial I F) :
    ∃ (n : ℕ) (b : MvPolynomial I O), MvPolynomial.map u b =
      MvPolynomial.C (u π) ^ n * q := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨n,b,hb⟩ := coeff x
    exact ⟨n,MvPolynomial.C b,by rw [MvPolynomial.map_C,hb,map_mul,map_pow]⟩
  | add p q hp hq =>
    exact n7DenomAdd (MvPolynomial.map (σ := I) u) (MvPolynomial.C π)
      (MvPolynomial.C (u π)) (MvPolynomial.map_C u π) p q hp hq
  | mul_X p i hp =>
    obtain ⟨n,b,hb⟩ := hp
    exact ⟨n,b * MvPolynomial.X i,by rw [map_mul,MvPolynomial.map_X,hb,mul_assoc]⟩

/-- Keep the source and target rings opaque when stating the coordinate identities. -/
abbrev N7HyperplaneFormula {O F I R S : Type} [CommRing O] [Field F]
    [CommRing R] [CommRing S] (mk : MvPolynomial I O →+* R)
    (u : O →+* F) (E : MvPolynomial I F →+* S) (d : I → S) (i : I) (t : R) : Prop :=
  ∃ α : R →+* S, Function.Injective α ∧
    (∀ q : MvPolynomial I O, α (mk q) = E (MvPolynomial.map u q)) ∧
    (∀ k : I, α (mk (MvPolynomial.X k)) = d k) ∧
    JPGeoSatIdeal t (Ideal.span (Set.range fun _ : Unit => mk (MvPolynomial.X i))) =
      Ideal.comap α (Ideal.span {d i})

private theorem n7ContractKernel {O F I L S : Type} [CommRing O] [Field F]
    [NontriviallyNormedField L] [CommRing S]
    (u : O →+* F) (v : F →+* L) (T : Set (I → L)) (E : MvPolynomial I F →+* S)
    (ker : RingHom.ker E = n7FullChartKernel v T) :
    ∀ q : MvPolynomial I O, q ∈ n7FullChartKernel (v.comp u) T ↔
      E (MvPolynomial.map u q) = 0 := by
  intro q
  change _ ↔ MvPolynomial.map u q ∈ RingHom.ker E
  rw [ker]
  unfold n7FullChartKernel
  simp only [Ideal.mem_iInf,RingHom.mem_ker]
  refine forall_congr' fun w => ?_
  exact (congrArg (fun a : L => a = 0)
    (MvPolynomial.eval₂Hom_map_hom u w.val v q).symm).to_iff

private theorem n7DenomImage {O F I S : Type} [CommRing O] [Field F] [CommRing S]
    (u : O →+* F) (π : O) (E : MvPolynomial I F →+* S)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x)
    (onto : Function.Surjective E) (y : S) :
    ∃ (n : ℕ) (b : MvPolynomial I O), E (MvPolynomial.map u b) =
      E (MvPolynomial.C (u π)) ^ n * y := by
  obtain ⟨q,rfl⟩ := onto y
  obtain ⟨n,b,hb⟩ := n7PolyDenom (I := I) u π coeff q
  exact ⟨n,b,by rw [hb,map_mul,map_pow]⟩

private theorem n7LiftInjective {R S : Type} [CommRing R] [CommRing S]
    (C : Ideal R) (f : R →+* S) (h : ∀ q : R, q ∈ C ↔ f q = 0) :
    ∃ α : (R ⧸ C) →+* S, Function.Injective α ∧ ∀ q, α (Ideal.Quotient.mk C q) = f q := by
  let α := Ideal.Quotient.lift C f (fun q hq => (h q).mp hq)
  refine ⟨α, (injective_iff_map_eq_zero α).mpr ?_, fun q => rfl⟩
  intro x hx
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h q).mpr hx)

private theorem n7FullContractAux {O F I S : Type} [CommRing O] [Field F] [CommRing S]
    (u : O →+* F) (π : O) (hn : u π ≠ 0)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x)
    (C : Ideal (MvPolynomial I O)) (E : MvPolynomial I F →+* S) (d : I → S) (i : I)
    (ker : ∀ q : MvPolynomial I O, q ∈ C ↔ E (MvPolynomial.map u q) = 0)
    (onto : Function.Surjective E) (coord : ∀ k : I, E (MvPolynomial.X k) = d k) :
    N7HyperplaneFormula (Ideal.Quotient.mk C) u E d i
      (Ideal.Quotient.mk C (MvPolynomial.C π)) := by
  obtain ⟨α,inj,hα⟩ := n7LiftInjective C (E.comp (MvPolynomial.map u)) ker
  have mk (q : MvPolynomial I O) : α (Ideal.Quotient.mk C q) = E (MvPolynomial.map u q) :=
    hα q
  have coor (k : I) : α (Ideal.Quotient.mk C (MvPolynomial.X k)) = d k := by
    rw [mk,MvPolynomial.map_X,coord]
  have scalar : α (Ideal.Quotient.mk C (MvPolynomial.C π)) = E (MvPolynomial.C (u π)) := by
    rw [mk,MvPolynomial.map_C]
  refine ⟨α,inj,mk,coor,?_⟩
  rw [← coor i]
  apply n7PrincipalContract α inj
  · rw [scalar]
    exact ((isUnit_iff_ne_zero.mpr hn).map (MvPolynomial.C (σ := I))).map E
  · intro y
    obtain ⟨n,b,hb⟩ := n7DenomImage u π E coeff onto y
    exact ⟨n,Ideal.Quotient.mk C b,by rw [mk,scalar,hb]⟩

abbrev N7HyperplaneResult (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
    (π : O) (z : R) (contract : Prop) : Prop :=
  let H := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range fun _ : Unit => z))
  Module.Flat O R ∧ Module.Flat O (R ⧸ H) ∧ contract

/-- The tensor-ring operations are formed before specializing to a chart's sections. -/
abbrev N7TensorHyperplane {K F B O I : Type} [Field K] [Field F] [Algebra K F]
    [CommRing B] [Algebra K B] [CommRing O] (u : O →+* F)
    (C : Ideal (MvPolynomial I O)) (d : I → B) (i : I) (π : O) : Prop :=
  let z := fun k => (1 : F) ⊗ₜ[K] d k
  let E := MvPolynomial.aeval (R := F) z
  N7HyperplaneFormula (Ideal.Quotient.mk C) u E.toRingHom z i
    (algebraMap O (MvPolynomial I O ⧸ C) π)

private theorem n7TensorContract {K F B O I L : Type} [Field K] [Field F] [Algebra K F]
    [CommRing B] [Algebra K B] [CommRing O] [NontriviallyNormedField L]
    (u : O →+* F) (v : F →+* L) (T : Set (I → L)) (d : I → B) (i : I)
    (π : O) (hn : u π ≠ 0)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x) :
    let z := fun k => (1 : F) ⊗ₜ[K] d k
    let E := MvPolynomial.aeval (R := F) z
    RingHom.ker E = n7FullChartKernel v T → Function.Surjective E →
    N7TensorHyperplane (K := K) u (n7FullChartKernel (v.comp u) T) d i π := by
  intro z E ker onto
  exact n7FullContractAux u π hn coeff (n7FullChartKernel (v.comp u) T)
    E.toRingHom z i (n7ContractKernel u v T E.toRingHom ker) onto
    (fun k => MvPolynomial.aeval_X (R := F) z k)

private theorem n7ChartContract {K F O L : Type} [Field K] [Field F]
    [NontriviallyNormedField L] [Algebra K F] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] [IsAlgClosed L] [CommRing O]
    (u : O →+* F) (π : O) (hn : u π ≠ 0)
    (coeff : ∀ x : F, ∃ (n : ℕ) (b : O), u b = u π ^ n * x)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let T := {v : I → L | ∃ (Q : A.pointsOver L) (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    N7TensorHyperplane (K := K) u (n7FullChartKernel ((algebraMap F L).comp u) T) d i π := by
  intro T d
  exact n7TensorContract (K := K) u (algebraMap F L) T d i π hn coeff
    (n7ChartTensorKernel F L A f hproj j).1 (n7ChartTensorGenerators F A f hproj j).2.2

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

private theorem n7ClearFieldCoeff (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] (π : n7_integer_ring M) (hirr : Irreducible π) :
    let O := n7_integer_ring M
    let u := algebraMap O M
    ∀ x : M, ∃ (n : ℕ) (b : O), u b = u π ^ n * x := by
  intro O u x
  letI : IsDiscreteValuationRing O := n7_integer_dvr M
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨0,⟨x,hx⟩,by rw [pow_zero,one_mul] <;> rfl⟩
  have nx : x ≠ 0 := by intro e; apply hx; simp [e]
  have small : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
  let b : O := ⟨x⁻¹,small⟩
  have hb : u b = x⁻¹ := rfl
  have nb : b ≠ 0 := fun h => inv_ne_zero nx (hb.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,w,hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible nb hirr
  refine ⟨n,w.val,?_⟩
  rw [← map_pow,← hw,map_mul,hb,mul_comm (x⁻¹),mul_assoc,inv_mul_cancel₀ nx,mul_one]

theorem n7FullHyperplaneContraction {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let O := n7_integer_ring M
    let coeffMap := (valuationSubring p L).subtype.comp (n7_integer_map M)
    let T := {v : I → L | ∃ (Q : A.pointsOver L) (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := n7FullChartKernel coeffMap T
    let R := MvPolynomial I O ⧸ C
    let z := fun k => Ideal.Quotient.mk C (MvPolynomial.X k)
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    N7HyperplaneResult O R π (z i)
      (N7TensorHyperplane (K := K) (algebraMap O M) C d i π) := by
  intro O coeffMap T C R z d
  have flat := n7FullChartFlat (p := p) (L := L) (K := K) (I := I) M π hirr A f hproj j i
  refine ⟨flat.1,flat.2.1,?_⟩
  have hn : algebraMap O M π ≠ 0 := fun h => hirr.ne_zero (Subtype.ext h)
  have scalar : coeffMap = (algebraMap M L).comp (algebraMap O M) :=
    RingHom.ext (fun _ => rfl)
  unfold C
  rw [scalar]
  exact n7ChartContract (K := K) (L := L) (O := ↥O) (F := ↥M)
    (algebraMap O M) π hn (n7ClearFieldCoeff M π hirr) A f hproj j i

#print axioms n7FullHyperplaneContraction
end
end Q484.PackSeven
