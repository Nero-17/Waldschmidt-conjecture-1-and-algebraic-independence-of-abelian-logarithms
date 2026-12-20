import Q484.CrystalFull.TransportGraphComplete
namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
set_option maxHeartbeats 1400000

private theorem transport_source_adj_map {S : Type*} [CommRing S] (ι : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.map ι = (A.map ι).adjugate := by
  change ι.mapMatrix A.adjugate = (ι.mapMatrix A).adjugate
  rw [RingHom.map_adjugate]

theorem transport_source_adjugate (A B X Y Z : Matrix (Fin 2) (Fin 2) R)
    (ha : A * X = Z * A) (hb : B * Y = Z * B) :
    A * X * A.adjugate * B = A * A.adjugate * (B * Y) := by
  rw [ha,hb,mul_assoc Z A,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,one_mul,mul_one]

theorem transport_source_separated [IsAdicComplete (Ideal.span {(p:R)}) R]
    (ι : R →+* K) (A B X Y : Matrix (Fin 2) (Fin 2) R)
    (ha : IsUnit (A.map ι))
    (sq : ∀ n : ℕ, let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      ∃ Z : Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1)),  A.map π * X.map π = Z * A.map π ∧ B.map π * Y.map π = Z * B.map π) :
    B.map ι * Y.map ι =
      ((A.map ι).det⁻¹ • (A.map ι * X.map ι * (A.map ι).adjugate)) * B.map ι := by
  have e : A * X * A.adjugate * B = A * A.adjugate * (B * Y) := by
    funext i
    apply IsHausdorff.funext' (Ideal.span {(p:R)})
    intro n j
    cases n with
    | zero => exact Ideal.Quotient.eq.mpr (by simp)
    | succ n =>
      let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
      obtain ⟨Z,hx,hy⟩ := sq n
      have hm : (A * X * A.adjugate * B).map π = (A * A.adjugate * (B * Y)).map π := by
        simp only [Matrix.map_mul,transport_source_adj_map]
        exact transport_source_adjugate _ _ _ _ Z hx hy
      exact congrFun (congrFun hm i) j
  have he := congrArg (fun T => Matrix.map T ι) e
  simp only [Matrix.map_mul,transport_source_adj_map] at he
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp ha
  rw [Matrix.smul_mul,he,Matrix.mul_adjugate,Matrix.smul_mul,one_mul,inv_smul_smul₀ hdet.ne_zero]
#print axioms transport_source_separated
end Q484.Crystal
