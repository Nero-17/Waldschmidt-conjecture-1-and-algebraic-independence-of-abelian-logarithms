import Q484.SingleCrystal.ChainPowerParameters
import Q484.SingleCrystal.ChainSource
namespace Q484.JointCrystal
open Filter Q484.Scales
set_option maxHeartbeats 2000000

theorem manyNodeSampleParameters {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (I : Type) [Fintype I] (A d pole recvCount awayCount : ℕ) :
    let T := Fintype.card (CurveBoxBlock I)
    ∃ c : ℕ, T ≤ c ∧ awayCount ≤ c ∧ ∀ᶠ i in atTop,
    let N := m i ^ k
    let R := smoothR (m i)
    let P := ⌈R^31⌉₊^2
    ∃ q : ℕ, 0 < q ∧ (c:ℝ) ≤ R ∧ c ≤ P ∧ 3*(P.choose 2*T) < N^2 ∧
      3*(P*P) < N^2 ∧ (∀ t : ℕ, t ≤ N^A → 3*((t*N^d)*P.choose c) < q^c) ∧
      T*pole*q ≤ N^2 ∧ T*recvCount*q ≤ N^2 ∧
      2*q*Fintype.card I ≤ ⌊(N:ℝ)^ε⌋₊ ∧ 2*q ≤ ⌊(N:ℝ)^ε⌋₊ := by
  intro T
  let M := T + awayCount + Fintype.card I + 1
  let C := pole + recvCount
  obtain ⟨c,hc,hm,ev⟩ := curve_power_parameters scale hk he A d M C T 1
  refine ⟨c,hc,by unfold M at hm; omega,?_⟩
  filter_upwards [ev,(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (c:ℝ))]
    with i hi hR
  intro N R P
  obtain ⟨q,hq,cp,hinj,hp,ht,hmul,hfloor⟩ := hi
  have htM : T ≤ M := by unfold M; omega
  have hcount (x : ℕ) (hx : x ≤ C) : T*x*q ≤ N^2 := by
    calc
      _ ≤ M*C*q := Nat.mul_le_mul_right q (Nat.mul_le_mul htM hx)
      _ = C*(q*M) := by ring
      _ ≤ 3*(2*C)*(q*M) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := hmul
  have hsize (x : ℕ) (hx : x ≤ M) : 2*q*x ≤ ⌊(N:ℝ)^ε⌋₊ := by
    calc
      _ = q*x*2 := by ring
      _ ≤ q*M*3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) (by decide)
      _ ≤ _ := hfloor
  exact ⟨q,hq,hR,cp,by simpa using hinj,hp,ht,hcount pole (by unfold C; omega),
    hcount recvCount (by unfold C; omega),hsize _ (by unfold M; omega),
    by simpa using hsize 1 (by unfold M; omega)⟩
#print axioms manyNodeSampleParameters
end Q484.JointCrystal
