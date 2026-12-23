import U16_basis
import U16FrobeniusEigenComponents
import Q484.SignedDirection.DirectionPairExists

namespace Q484.Signed
open Module
open scoped Matrix Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096

variable {L W E κ : Type*} [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [AddCommGroup E] [Module ℚ E] [Fintype κ] [DecidableEq κ]

/-- Interpolate AC on the same basis. Only the values at zero and one
are part of the definition of the vector pairing in the project. -/
private theorem u16ExtendRaw (q : κ → L) (H : Sym2 κ → L)
    (ω η reg : W) (pair : W →ₗ[L] W →ₗ[L] L) (m : L) (pω : pair ω ω = 0)
    (raw : ∀ z : L, z = 0 ∨ z = 1 → pair reg (η + z • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) + z • Matrix.vecMulVec q q)).det /
        m^2 / pair ω (η + z • ω) ^ (Fintype.card κ - 1)) (z : L) :
    pair reg (η + z • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) + z • Matrix.vecMulVec q q)).det /
        m^2 / pair ω (η + z • ω) ^ (Fintype.card κ - 1) := by
  have h0 := raw 0 (Or.inl rfl)
  have h1 := raw 1 (Or.inr rfl)
  simp only [map_add,map_smul,smul_eq_mul,pω,mul_zero,add_zero,
    Matrix.det_smul,Q484.Height.pencil_det,div_eq_mul_inv] at h0 h1 ⊢
  linear_combination (1-z)*h0 + z*h1

variable [Nonempty κ]

private theorem u16DivideOnce (r : L) (d : L) :
    r / d ^ (Fintype.card κ - 1) / d = r / d ^ Fintype.card κ := by
  have h : d ^ Fintype.card κ = d ^ (Fintype.card κ - 1) * d := by
    rw [← pow_succ,Nat.sub_add_cancel Fintype.card_pos]
  rw [h]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] L]

/-- Both coordinate rows are evaluated on one vector regulator, with
the original lattice index and the AC polarization without a half. -/
theorem u16Pair (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (A B C D : ℚ_[p]) (ht : A + D = (a : ℚ_[p]) / p)
    (hd : A * D - B * C = 1 / (p : ℚ_[p]))
    (φ : W →ₗ[L] W) (ω η : W)
    (hω : φ ω = algebraMap ℚ_[p] L A • ω + algebraMap ℚ_[p] L B • η)
    (hη : φ η = algebraMap ℚ_[p] L C • ω + algebraMap ℚ_[p] L D • η)
    (basis : W ≃ₗ[L] (Fin 2 → L)) (bω : basis ω = ![1,0]) (bη : basis η = ![0,1])
    (α β : L) (hs : α + β = (a : L)) (hm : α * β = (p : L))
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (sym : ∀ x y, T x y = T y x)
    {U : Submodule ℚ E} (b : Basis κ ℚ U) (m d : ℚ_[p]) (hd₀ : d ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = algebraMap ℚ_[p] L d) (pηω : pair η ω = -algebraMap ℚ_[p] L d) :
    let ι := algebraMap ℚ_[p] L
    let M := signedMatrix (p : ℚ_[p]) (a : ℚ_[p])
    let F : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![0, -(1/(p:ℚ_[p])); 1, (a:ℚ_[p])/p]
    let c := fun i => signedSlope A B (M i 0) (M i 1)
    let q := fun i => Q (b i)
    let H : Sym2 κ → L := Sym2.lift ⟨fun i j => T (b i) (b j),fun _ _ => sym _ _⟩
    let dir := fun z : ℚ_[p] => η + ι z • ω
    let num := fun z : ℚ_[p] =>
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) + ι z • Matrix.vecMulVec q q)).det / (ι m)^2
    let r := Fintype.card κ
    let Reg := fun z : ℚ_[p] => signedRegulator q H ((-2/d)^r/m^2) z
    B ≠ 0 ∧ α ≠ β ∧
    (∃ x y : W, ω = x + y ∧ φ x = α⁻¹ • x ∧ φ y = β⁻¹ • y ∧
      (-(β^2) / (p : L)^2) • x + (-(α^2) / (p : L)^2) • y = -φ (φ ω) ∧
      (β^3 / (p : L)^2) • x + (α^3 / (p : L)^2) • y = (p : L) • φ (φ (φ ω))) ∧
    F^2 * !![-1,0;0,(p:ℚ_[p])] * M = (1-F)^2 ∧
    M.det = -(((p:ℚ_[p])+1-a)^2)/(p:ℚ_[p]) ∧ M.det ≠ 0 ∧ c 0 ≠ c 1 ∧
    (∀ i, ∃ t : ℤ_[p], IsUnit t ∧ (t : ℚ_[p]) = M i 0) ∧
    (∃ reg, regulatorPairing Q T ω η pair b reg (ι m)) ∧
    ∀ reg, regulatorPairing Q T ω η pair b reg (ι m) →
      ∃ x y : L, reg = x • ω + y • φ ω ∧
      (∀ z : ℚ_[p], pair ω (dir z) ≠ 0 ∧
        pair reg (dir z) = num z / pair ω (dir z) ^ (r-1) ∧
        pair reg (dir z) / pair ω (dir z) = num z / pair ω (dir z) ^ r ∧
        pair reg (dir z) / pair ω (dir z) = x + y * (ι A - ι B * ι z) ∧
        x + y * (ι A - ι B * ι z) = Reg z) ∧
      ∀ i, ι (M i 0) * x + ι (M i 1) * y = ι (M i 0) * Reg (c i) := by
  intro ι M F c q H dir num r Reg
  obtain ⟨hB,_,_,u,w,_,hchange,det,ne,_,sep⟩ := u16Basis hp a ha A B C D ht hd
  obtain ⟨distinct,_,ν,μ,decomp,hν,hμ,_⟩ :=
    u16FrobeniusEigenComponents p hp a ha A B C D ht hd ι φ ω η hω hη α β hs hm
  have pn : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have dn : ι d ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hd₀
  have bn : ι B ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hB
  refine ⟨hB,distinct,⟨ν,μ,decomp,hν,hμ,u16EigenRows (p:L) α β pn hm φ ω ν μ decomp hν hμ⟩,
    hchange,det,ne,sep,?_,regulatorPairing_exists Q T ω η pair (ι d) dn pω pη pωη pηω b (ι m),?_⟩
  · intro i
    fin_cases i
    · refine ⟨_,u,?_⟩
      rfl
    · refine ⟨_,w,?_⟩
      rfl
  intro reg hr
  let y := basis reg 1 / ι B
  let x := basis reg 0 - y * ι A
  have yB : y * ι B = basis reg 1 := div_mul_cancel₀ _ bn
  have coord : reg = x • ω + y • φ ω := by
    apply basis.injective
    rw [hω,map_add,map_smul,map_smul,map_add,map_smul,map_smul,bω,bη]
    funext i
    fin_cases i <;> simp [x]
    · rw [Algebra.smul_def]
      change basis reg 0 = basis reg 0 - y * ι A + ι A * y
      rw [mul_comm (ι A) y,sub_add_cancel]
    · rw [Algebra.smul_def]
      exact yB.symm.trans (mul_comm y (ι B))
  have raw := regulatorPairing.raw Q T ω η pair sym b reg (ι m) hr
  have ac (z : ℚ_[p]) : pair reg (dir z) = num z / pair ω (dir z) ^ (r-1) :=
    u16ExtendRaw q H ω η reg pair (ι m) pω raw (ι z)
  have norm (z : ℚ_[p]) : x + y * (ι A - ι B * ι z) = Reg z := by
    have hr' : reg = x • ω + y • (ι A • ω + ι B • η) := by rw [← hω,coord]
    exact (rawRegulatorPair q H A B d z hd₀ (ι m) x y ω η reg pair
      pω pη pωη pηω hr' (ac z)).trans (signedRegulator_det q H (-2/d) m z).symm
  refine ⟨x,y,coord,?_,?_⟩
  · intro z
    have den : pair ω (dir z) = ι d := by
      simp only [dir,map_add,map_smul,smul_eq_mul,pω,pωη,mul_zero,add_zero,ι]
    refine ⟨den.trans_ne dn,ac z,?_,?_,norm z⟩
    · rw [ac z]
      exact u16DivideOnce (κ := κ) (num z) (pair ω (dir z))
    · rw [den,div_eq_iff dn,coord,hω]
      simp only [dir,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,pω,pη,pωη,pηω]
      ring
  · intro i
    have hn : M i 0 ≠ 0 := by
      obtain ⟨h₀,h₁,_⟩ := signedFieldNonzero ℚ_[p] hp a ha
      fin_cases i
      · exact h₀
      · exact h₁
    have hu : ι (M i 0) ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hn
    have slope : ι (c i) = signedSlope (ι A) (ι B) (ι (M i 0)) (ι (M i 1)) := by
      simp only [c,signedSlope,map_div₀,map_sub]
    rw [← norm (c i),slope]
    exact (signedPairing _ _ _ _ x y hu bn).symm

#print axioms u16Pair
end
end Q484.Signed
