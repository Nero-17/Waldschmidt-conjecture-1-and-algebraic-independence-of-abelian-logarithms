import Q484.Crystal.ExceptionKernelChart
import Q484.Crystal.ExceptionAlgebraic
import Q484.Crystal.ExceptionComparisonSquare
import Q484.Crystal.ExceptionCrystalAction
import Q484.Crystal.ExceptionTranspose
import Q484.Crystal.ExceptionOriginal
import Q484.Crystal.ExceptionReverse
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

local notation "M₂" => Matrix (Fin 2) (Fin 2) K
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion
open Module TensorProduct
theorem exceptionDirectBounds (M : α → ι → Frame K) (s : Finset α)
    (e : Fin s.card ≃ ↥s) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → Frame K)
    {C R : Type} [AddCommGroup C] [Module K C] [AddCommGroup R] [Module K R]
    (rB : Basis (Fin 2) K R) (ref : C ≃ₗ[K] R) (u : ι → Module.End K C)
    (rA : ∀ d, A d = LinearMap.toMatrix rB rB
      (ref.toLinearMap.comp ((u d).comp ref.symm.toLinearMap)))
    (Q : α → Type) [∀ x, AddCommGroup (Q x)] [∀ x, Module k (Q x)]
    (dB : ∀ x, Basis (Fin 2) k (Q x))
    (moving : ∀ x, C ≃ₗ[K] (K ⊗[k] Q x))
    (rM : ∀ x d, M x d = LinearMap.toMatrix ((dB x).baseChange K) ((dB x).baseChange K)
      ((moving x).toLinearMap.comp ((u d).comp (moving x).symm.toLinearMap)))
    (rX : ∀ i, (X i).transpose = LinearMap.toMatrix rB ((dB (e i)).baseChange K)
      (ref.symm.trans (moving (e i))).toLinearMap)
    (cup : ∀ x, (K ⊗[k] Q x) →ₗ[K] (K ⊗[k] Q x) →ₗ[K] K)
    (alt : ∀ x z, cup x z z = 0)
    (target : ∀ x, cup x ((dB x).baseChange K 0) ((dB x).baseChange K 1) = 1)
    (norm : ∀ x, cup x (moving x (ref.symm (rB 0))) (moving x (ref.symm (rB 1))) = 1)
    (kernel : ∀ p : MvPolynomial (Slots (Fin s.card)) k,
      MvPolynomial.aeval (entries X) p = 0 ↔
        p ∈ Ideal.span (Set.range (manyDet (σ := Fin s.card) k)))
    {D : Type} [Ring D] (ρ : D →+* M₂)
    (E : Subring D) (j : D) (basis : ι → D)
    (generated : ∀ d, basis d ∈ Subring.closure (insert j (E : Set D)))
    (realize : ∀ d, A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    (diag : ∀ x ∈ E, ρ x 0 1 = 0 ∧ ρ x 1 0 = 0)
    {a b q : K} (hab : a ≠ b)
    (swap : ρ j * !![a, 0; 0, b] = !![b, 0; 0, a] * ρ j)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0)
    (square : ρ (j * j) = q • (1 : M₂))
    {κ : Type} (N : α → κ → Frame K) (σ : α → κ ≃ ι)
    (V : α → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module k (V x)]
    (bB : ∀ x, Basis (Fin 2) k (V x)) (pull : ∀ x, Q x ≃ₗ[k] V x)
    (W : α → Type) [∀ x, AddCommGroup (W x)] [∀ x, Module K (W x)]
    (src : ∀ x, W x ≃ₗ[K] (K ⊗[k] V x))
    (v : ∀ x, κ → Module.End K (W x)) (red : ∀ x, C →ₗ[K] W x)
    (rN : ∀ x d, N x d = LinearMap.toMatrix ((bB x).baseChange K) ((bB x).baseChange K)
      ((src x).toLinearMap.comp ((v x d).comp (src x).symm.toLinearMap)))
    (nat : ∀ x ∈ s, ∀ z, (pull x).toLinearMap.baseChange K (moving x z) = src x (red x z))
    (comm : ∀ x ∈ s, ∀ d z, v x d (red x z) = red x (u (σ x d) z)) :
    Algebra.trdeg k (periodField k (endoEntries N) s) ≤ ((3 * s.card : ℕ) : Cardinal) ∧
    ((3 * s.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) s) + 1 ∧
    (ρ j 0 1 ∈ (⊥ : IntermediateField k K) →
      Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal)) := by
  rw [exceptionQuotient k N M s σ (fun x => exceptionInversePullback (bB x) (dB x) (pull x))
    (by
      intro x hx d
      rw [rN, rM]
      exact exceptionComparisonSquare (bB x) (dB x) (pull x) (src x) (moving x) (red x)
        (nat x hx) (v x d) (u (σ x d)) (comm x hx d))]
  let Y := fun i => (X i).transpose
  have act (i : Fin s.card) := exceptionCrystalAction rB ((dB (e i)).baseChange K)
    ref (moving (e i)) u (cup (e i)) (alt (e i)) (target (e i)) (norm (e i))
  have detY : ∀ i, (Y i).det = 1 := by
    intro i
    unfold Y
    rw [rX]
    exact (act i).1
  have inter : ∀ i d, Y i * A d = M (e i) d * Y i := by
    intro i d
    unfold Y
    rw [rX, rA, rM]
    exact (act i).2 d
  obtain ⟨C,hc,U,hu,hcA⟩ := exceptionBetti k ρ E j basis A generated realize descend diag hab swap hq hn square
  let order : Fin (3 * s.card) ≃ Fin s.card × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm])
  have h := exceptionKernelChart k X kernel
  let f := exceptionTransportFrame (M := M) (s := s) e A spanA Y detY inter
    (chartIndex (fun _ => true) ∘ order) (h.comp order order.injective) C hc U hu hcA
  have gen : f.generator := exceptionGenerator f ρ E j basis generated realize descend hab swap hq hn square
  obtain ⟨J,u,v,t,hu',hs,ht,hnz,hJ,hgen⟩ := gen
  have bounds := (cmJointBounds f.A (fun r => M (f.e r)) f.spanA f.X f.detX f.intertwine
    f.pick f.free f.P f.hd f.U f.ha f.he J hu' hs ht hnz hJ hgen).symm
  rw [← cmReferenceIndex k M s f.e] at bounds
  refine ⟨bounds.1, bounds.2, ?_⟩
  intro hx
  apply cmFrameAlgebraic f
  let L := (⊥ : IntermediateField k K).toSubfield
  have hsquare : ρ j * ρ j = q • (1 : M₂) := by rw [← map_mul, square]
  have sub : Subfield.closure ((L : Set K) ∪ {ρ j 0 1}) ≤ L := by
    apply Subfield.closure_le.mpr
    rintro z (hz | hz)
    · exact hz
    · rw [Set.mem_singleton_iff.mp hz]
      exact hx
  have incl : Subring.closure (insert j (E : Set D)) ≤
      (Subring.closure (insert (ρ j) (cmMatrices L : Set M₂))).comap ρ := by
    apply Subring.closure_le.mpr
    intro z hz
    change ρ z ∈ Subring.closure (insert (ρ j) (cmMatrices L : Set M₂))
    apply Subring.subset_closure
    rcases hz with rfl | hz
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (descend z hz)
  intro d i l
  change A d i l ∈ L
  rw [realize]
  have hmem := cm_single_generator L (ρ j) hab swap hq hn hsquare (incl (generated d))
  exact sub ((show ∀ r t, ρ (basis d) r t ∈ Subfield.closure ((L : Set K) ∪ {ρ j 0 1})
    from hmem) i l)

#print axioms exceptionDirectBounds
end Q484.Crystal

