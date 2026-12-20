import Q484.CrystalFull.JetManyFramesSample
import Q484.SignedFull.DirectFinalJetFrame

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull
noncomputable section
variable {ι I J K : Type} [NormedField K] [DecidableEq (Col I J)] {n : ℕ}

def finalManyXi (K : Type) [NormedField K] (label : ι → I ⊕ Fin 2)
    (e : Fin n ≃ Col I J) (i : ι) (t : Fin n) (b : Fin 2) : K :=
  (label i).elim (fun k => (Pi.single (e t) 1 : Col I J → K) (.log k b)) (fun _ => 0)

def finalManyXiZero (marks : MarkIndex I J → K) (label : ι → I ⊕ Fin 2)
    (e : Fin n ≃ Col I J) (i : ι) (t : Fin n) (b : Fin 2) : K :=
  (label i).elim (fun k => (Pi.single (e t) 1 : Col I J → K) .scalar * marks (.inl (k,b))) (fun _ => 0)

def finalManyXiStar (K : Type) [NormedField K] (label : ι → I ⊕ Fin 2)
    (e : Fin n ≃ Col I J) (i : ι) (t : Fin n) (b : Fin 2) : K :=
  (label i).elim (fun _ => 0) (fun k => (Pi.single (e t) 1 : Col I J → K) (.moving b k))

theorem finalManySource (marks : MarkIndex I J → K) (label : ι → I ⊕ Fin 2)
    (e : Fin n ≃ Col I J) (n₀ : ℕ) :
    jetManySample (finalManyXi K label e) (finalManyXiZero marks label e)
      (finalManyXiStar K label e) (fun i => (label i).isLeft) n₀ (fun _ => 1) =
      fun i t => finalSourceVector n₀ marks (label i) (e t) := by
  funext i t b
  cases h : label i <;>
    simp [jetManySample, finalManyXi, finalManyXiZero, finalManyXiStar, finalSourceVector,
      h, mul_assoc]

#print axioms finalManySource
end
end Q484.Signed.Direct
