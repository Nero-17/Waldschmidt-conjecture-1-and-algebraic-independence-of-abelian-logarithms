import U3CommonEmbeddingWitness

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.U3Common
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

section
variable {I : Type} {N : ℕ} {M : Type*} [AddCommGroup M]
local notation "V" => (I → ZMod N)

private theorem recoverLabels (hN : 0 < N) (Q : M) (a : V →+ M)
    (ha : Function.Bijective (gridPoint Q a)) :
    Function.Injective a ∧ ∀ z : M, N • z = 0 → ∃ v, a v = z := by
  let j : Fin N := ⟨0,hN⟩
  constructor
  · intro v w h
    have he : gridPoint Q a (j,v,0) = gridPoint Q a (j,w,0) := by
      apply Subtype.ext
      simp only [gridPoint,h]
    exact congrArg (fun s : FullGrid I N => s.2.1) (ha.1 he)
  · intro z hz
    let row : GridPoints I N Q := ⟨(j,z,0), by
      change N • z = (0 : ℕ) • (N • Q)
      rw [hz,zero_smul], by intro i; exact smul_zero N⟩
    obtain ⟨⟨k,v,S⟩,he⟩ := ha.2 row
    have hk : k = j := congrArg (fun t : GridPoints I N Q => t.val.1) he
    have hv : k.val • Q + a v = z := congrArg (fun t : GridPoints I N Q => t.val.2.1) he
    subst k
    exact ⟨v,by simpa [j] using hv⟩

def GridRelabel (Q P : M) (a b : V →+ M) : Prop :=
  ∃! w : V, a w = P - Q ∧ ∃ T : V ≃+ V,
    (∀ v, a (T v) = b v) ∧
    (∀ U : V ≃+ V, (∀ v, a (U v) = b v) → U = T) ∧
    (∀ (j : Fin N) (v : V) (S : I → V),
      (gridPoint Q a (j,T v + j.val • w,fun i => T (S i))).val =
      (gridPoint P b (j,v,S)).val) ∧
    (∀ (j : Fin N) (v : V) (S : I → V),
      (gridPoint P b (j,T.symm (v - j.val • w),fun i => T.symm (S i))).val =
      (gridPoint Q a (j,v,S)).val)

private theorem relabelFromRows (hN : 0 < N) (Q P : M) (a b : V →+ M)
    (same : N • P = N • Q) (ha : Function.Bijective (gridPoint Q a))
    (hb : Function.Bijective (gridPoint P b)) : GridRelabel Q P a b := by
  obtain ⟨ia,oa⟩ := recoverLabels hN Q a ha
  obtain ⟨ib,ob⟩ := recoverLabels hN P b hb
  obtain ⟨w,hw⟩ := oa (P-Q) (by rw [smul_sub,same,sub_self])
  have killed (f : V →+ M) (v : V) : N • f v = 0 := by
    have h : N • v = 0 := by
      funext i
      simp [Pi.smul_apply,nsmul_eq_mul]
    rw [← map_nsmul,h,map_zero]
  choose t ht using fun v => oa (b v) (killed b v)
  let f : V →+ V := {
    toFun := t
    map_zero' := ia (by rw [ht,map_zero,map_zero])
    map_add' := fun v u => ia (by rw [ht,map_add,map_add,ht,ht]) }
  have bij : Function.Bijective f := by
    constructor
    · intro v u h
      apply ib
      exact (ht v).symm.trans ((congrArg a h).trans (ht u))
    · intro v
      obtain ⟨u,hu⟩ := ob (a v) (killed a v)
      exact ⟨u,ia ((ht u).trans hu)⟩
  let T := AddEquiv.ofBijective f bij
  have act (v : V) : a (T v) = b v := ht v
  have inv (v : V) : b (T.symm v) = a v := by rw [← act,T.apply_symm_apply]
  refine ⟨w,⟨hw,T,act,?_,?_,?_⟩,fun w' h => ia (h.1.trans hw.symm)⟩
  · intro U hU
    apply AddEquiv.ext
    intro v
    exact ia ((hU v).trans (act v).symm)
  · intro j v S
    have eq : j.val • Q + a (T v + j.val • w) = j.val • P + b v := by
      rw [map_add,act,map_nsmul,hw,smul_sub]
      abel
    exact Prod.ext rfl (Prod.ext eq (funext fun i => act (S i)))
  · intro j v S
    have eq : j.val • P + b (T.symm (v - j.val • w)) = j.val • Q + a v := by
      rw [inv,map_sub,map_nsmul,hw,smul_sub]
      abel
    exact Prod.ext rfl (Prod.ext eq (funext fun i => inv (S i)))
end

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}

variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]

theorem u3SameLevelRelabel
    (univ : (baseChangeExtension Ω E).universal)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
             (baseChangeExtension Ω E).universal → bostPeriods E)
    (flat : A.MilneFiniteFlat) (model : milneGoodModel A)
    (norm : milneNormalization Ω A)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (x : E.points)
    {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [CompleteSpace F]
    {J : Type} [Finite J] (W : J → Set (Fin n → F)) (hW : ∀ j, W j ∈ 𝓝 0) :
    ∃ (log : E.points →+ (Fin n → F)) (m : ℕ) (S : Finset ℕ)
      (D : Family E (m • x) n),
      E.normalizedLog p c log ∧ 0 < m ∧ (∀ j, log (m • x) ∈ W j) ∧
      log x = (m : F)⁻¹ • log (m • x) ∧ (∀ q ∈ S, Nat.Prime q) ∧
      ∀ N : ℕ, 0 < N →
    ∃ L : IntermediateField K Ω, ∃ _nf : NumberField L,
    FiniteDimensional K L ∧ IsGalois K L ∧
    Module.finrank K L ≤ N ^ (n ^ 2 + n + 1) ∧
    unramifiedOutside K L (S ∪ N.primeFactors) ∧
    (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤
      divisionBoundConstant K S * (N : ℝ) ^ (n ^ 2 + n + 1 + 1) ∧
    (∀ z : Ω, z ^ N = 1 → z ∈ L) ∧
    (∀ σ : K →+* ℂ, letI := σ.toAlgebra; Compatible E Ω (m • x) (D σ) N L) ∧
    ∀ (Q P : fieldRows E.total L) (a b : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) (m • x) →
      N • towerPoints K L Ω E.total P = restrictPoints E.total (fieldPointArrow K Ω) (m • x) →
      Function.Bijective (gridPoint Q a) → Function.Bijective (gridPoint P b) →
      GridRelabel Q P a b := by
  obtain ⟨log,m,S,D,hn,hm,hw,back,hS,levels⟩ :=
    commonEmbeddingWitness E Ω univ bost flat model norm c hc x p W hW
  refine ⟨log,m,S,D,hn,hm,hw,back,hS,?_⟩
  intro N hN
  obtain ⟨L,nf,fin,gal,deg,ram,disc,roots,compatible⟩ := levels N hN
  refine ⟨L,nf,fin,gal,deg,ram,disc,roots,compatible,?_⟩
  intro Q P a b hQ hP ha hb
  refine relabelFromRows hN Q P a b ?_ ha hb
  apply towerPoints_injective K L Ω E.total
  rw [map_nsmul,map_nsmul,hP,hQ]

#print axioms u3SameLevelRelabel
end
end Q484.U3Common
