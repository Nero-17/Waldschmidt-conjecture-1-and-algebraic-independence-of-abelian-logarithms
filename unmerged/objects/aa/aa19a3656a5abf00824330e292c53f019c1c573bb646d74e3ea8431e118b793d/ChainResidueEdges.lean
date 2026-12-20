import Q484.SingleCrystal.ChainResidueDomain
import Q484.HeightComplex.MarkedContour

namespace Q484.Height.FW
open Set
set_option maxHeartbeats 800000

theorem chainResidueEdges {P : Periods} {U : Finset ℂ} {H : ℂ → ℂ}
    (a b : ℝ) (V : Finset ℂ) (G : ℂ → ℂ)
    (per : ∀ k x, offMarks P U x → H (x + period P k) = H x)
    (inside : ∀ x ∈ V, x ∈ residueDomain P a b)
    (free : ∀ z, (residueCoord P z).1 ∈ Icc a (a+1) → (residueCoord P z).2 ∈ Icc b (b+1) →
      z ∉ V → offMarks P U z)
    (eq : ∀ z, z ∉ residueDomain P a b → G z = H z) :
    let c := (residueCoord P).symm (a,b)
    (∀ x ∈ Icc (0 : ℝ) 1, G (c + x • P.a + P.b) = G (c + x • P.a)) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, G (c + P.a + y • P.b) = G (c + y • P.b)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (residueCoord P (c + x • P.a + y • P.b)).1 ∈ Icc a (a+1) ∧
      (residueCoord P (c + x • P.a + y • P.b)).2 ∈ Icc b (b+1)) := by
  intro c
  have ca : residueCoord P P.a = (1,0) := by
    simpa [period] using residueCoord_period P (1,0)
  have cb : residueCoord P P.b = (0,1) := by
    simpa [period] using residueCoord_period P (0,1)
  have cc : residueCoord P c = (a,b) := (residueCoord P).apply_symm_apply _
  have edge (z : ℂ) (k : ℤ × ℤ) (ha : (residueCoord P z).1 ∈ Icc a (a+1))
      (hb : (residueCoord P z).2 ∈ Icc b (b+1)) (hz : z ∉ residueDomain P a b)
      (ht : z + period P k ∉ residueDomain P a b) :
      G (z + period P k) = G z := by
    rw [eq _ ht, eq _ hz]
    exact per k z (free z ha hb (fun hv => hz (inside z hv)))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have he := edge (c + x • P.a) (0,1)
    simp only [residueDomain, Set.mem_preimage, Set.mem_prod, map_add, map_smul, ca, cb, cc, residueCoord_period, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at he
    simp [period, Set.mem_Icc] at he
    exact he hx.1 hx.2
  · intro y hy
    have he := edge (c + y • P.b) (1,0)
    simp only [residueDomain, Set.mem_preimage, Set.mem_prod, map_add, map_smul, ca, cb, cc, residueCoord_period, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at he
    simp [period, Set.mem_Icc] at he
    rw [add_right_comm c P.a]
    exact he hy.1 hy.2
  · intro x hx y hy
    simp only [map_add, map_smul, ca, cb, cc, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    simpa [Set.mem_Icc] using And.intro hx hy

#print axioms chainResidueEdges
end Q484.Height.FW

