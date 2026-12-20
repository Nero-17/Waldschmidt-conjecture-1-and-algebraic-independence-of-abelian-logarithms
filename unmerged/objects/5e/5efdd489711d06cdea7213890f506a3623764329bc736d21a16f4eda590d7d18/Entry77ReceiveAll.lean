import Q484.Katz.Entry77ReceiveDescent
namespace Q484.Katz
open Filter Topology Matrix
theorem entry77ReceiveAll {F K S : Type} [Field F] [NormedField K] {D : S → Type}
    [∀ v, NormedField (D v)] [∀ v, CompleteSpace (D v)]
    (φ : F →+* K) (emb : ∀ v, F →+* D v)
    (lift : ∀ v, D v →+* K) (iso : ∀ v x, ‖lift v x‖ = ‖x‖)
    (compat : ∀ v a, lift v (emb v a) = φ a)
    (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (C : ℕ → Matrix (Fin 2) (Fin 2) K)
    (hC : ∀ n i j, ∃ x, φ x = C n i j)
    (cut : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i j, ‖B⁻¹ i j - C n i j‖ ≤ δ) :
    ∃ (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)) (A : ℕ → Matrix (Fin 2) (Fin 2) F),
      (∀ v, (T v).map (lift v) = B) ∧ (∀ n, (A n).map φ = C n) ∧
      ∀ v n, ((A n).map (emb v) * T v).map (lift v) = C n * B := by
  choose a ha using hC
  let A := fun n => Matrix.of (a n)
  have hA (n) : (A n).map φ = C n := by ext i j; exact ha n i j
  have existsT (v : S) := entry77ReceiveDescent (lift v) (iso v) B hb C
    (fun n i j => ⟨emb v (a n i j),(compat v _).trans (ha n i j)⟩) cut
  choose T hT using existsT
  refine ⟨T,A,hT,hA,?_⟩
  intro v n
  have he : ((A n).map (emb v)).map (lift v) = C n := by
    ext i j
    exact (compat v _).trans (ha n i j)
  rw [Matrix.map_mul,he,hT]
#print axioms entry77ReceiveAll
end Q484.Katz
