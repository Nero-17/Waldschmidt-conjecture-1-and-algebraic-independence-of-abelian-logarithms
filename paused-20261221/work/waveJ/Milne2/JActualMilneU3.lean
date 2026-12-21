import SpanRows
open Module Filter
namespace Q484.Readout
variable {N : ℕ} [NeZero N] {I G E : Type}
  [Fintype I] [DecidableEq I] [Group G] [AddCommGroup E] [DistribMulAction G E]

theorem actualMilneOrderedRows
    (label : (I → ZMod N) →+ E) (hinj : Function.Injective label)
    (honto : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q P : E) (d : ℕ) (hdiv : N • Q = d • P) (hP : ∀ g : G, g • P = P)
    (k : ℕ) :
    ∃ action : G →* Equiv.Perm (Fin k → FullGrid I N),
      ∀ g p j, (action g p j).1 = (p j).1 ∧
        globalLetter label hinj honto Q (fun s : G => by rw [hdiv, smul_comm s d P, hP]) g
          (globalRow (p j).1.val (p j).2.1 (p j).2.2) =
          globalRow (action g p j).1.val (action g p j).2.1 (action g p j).2.2 := by
  exact ordered_rows_of_rational_multiple label hinj honto Q (d • P) hdiv
    (fun g : G => by rw [smul_comm g d P, hP]) k

end Q484.Readout
