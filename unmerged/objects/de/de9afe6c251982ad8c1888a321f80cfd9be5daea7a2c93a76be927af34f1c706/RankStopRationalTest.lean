import Q484.Height.MarkReduction
import Q484.HeightFull.RankStopRationalMatrix

namespace Q484.Height
open Q484.Crystal Q484.Readout
noncomputable section
variable {I J : Type} {K : Type*} [Field K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem rankStopRationalTest (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (v : MarkIndex I J → ℤ) (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ)
    (he : ∀ x, (A.map (Int.castRingHom ℂ)).mulVec x =
      (n:ℂ)^k • tensorAction k (markMatrix fst snd ((e:ℂ)/(n:ℂ)) 1
        (fun i => ((v (.inl (i,0)) : ℂ), (v (.inl (i,1)) : ℂ)))
        (fun j => (v (.inr j) : ℂ))) x)
    (hnK : (n : K) ≠ 0) {G : Type*}
    (ρ : G → (MarkWord I J k → K) → (MarkWord I J k → K))
    (image : ∀ (u : I → K × K) (c : J → K), ∃ g : G, ∀ x,
      ρ g x = (Matrix.of (fun i j : MarkWord I J k =>
        ∏ t, markFieldMatrix fst snd ((e:K)/(n:K)) 1 u c (i t) (j t))).mulVec x) :
    ∃ (g : G) (s : K), ∀ x, (A.map (Int.castRingHom K)).mulVec x = s • ρ g x := by
  have hB := rankStopRationalMatrix_cast ℂ fst snd e n (by exact_mod_cast hn) v
  rw [markFieldMatrix_complex] at hB
  have hP := rankStopRationalMatrix_cast K fst snd e n hnK v
  obtain ⟨g,hg⟩ := image
    (fun i => ((v (.inl (i,0)) : K), (v (.inl (i,1)) : K)))
    (fun j => (v (.inr j) : K))
  refine ⟨g,(n:K)^k,fun x => ?_⟩
  rw [hg]
  exact tensor_compare k _ A _ n hB he _ hP x

end
end Q484.Height

#print axioms Q484.Height.rankStopRationalTest
