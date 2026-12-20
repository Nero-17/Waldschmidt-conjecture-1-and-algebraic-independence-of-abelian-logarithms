import Q484.HeightFull.RankPairOrder
import Q484.HeightFull.RankPadicPair
import Q484.Height.BernardiUniqueGlobal

namespace Q484.Height
variable {I J G F K L : Type} [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
    [AddCommGroup G] [Field F] [CharZero F] [Field K] [Field L]
    [Algebra F L] [Algebra K L] {b H : G → F}

theorem rankFineEntries (P : I → G) (q : G →+ F) (hh : BernardiNormalized b H)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (q (P i)))
      (fun z : PairIndex I => algebraMap F L (heightPolar H (P z.val.1) (P z.val.2))))) :
    ∃ (B : LinearMap.BilinForm F (I → F)) (h : Sym2 I → F),
      (∀ i k, B (Pi.single i 1) (Pi.single k 1) = h s(i,k)) ∧
      (∀ i k, h s(i,k) = heightPolar H (P i) (P k)) ∧
      AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (q (P i)))
        (fun z => algebraMap F L (h z))) := by
  obtain ⟨B,f,h,he,hp,hq⟩ := rankPair (Pi.basisFun F I) P (heightPolar H) q hh.polar.1
  have hb (i k) := (he i k).trans (hp i k)
  have symm (i k) := (hb i k).trans ((hh.polar.1 _ _).trans (hb k i).symm)
  have he' := rankPairEntries_mk (Pi.basisFun F I) B symm
  refine ⟨B,rankPairEntries (Pi.basisFun F I) B,?_,fun i k => (he' i k).symm.trans (hb i k),?_⟩
  · simpa only [Pi.basisFun_apply] using he'
  have hj := rankPairOrder (K:=K) (L:=L) (Pi.basisFun F I) B f (by simpa only [hq,hb] using hi)
  simpa only [hq] using hj

theorem rankFineEntriesEquiv (P : I → G) (q : G →+ F) (hh : BernardiNormalized b H)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (q (P i)))
      (fun z : PairIndex I => algebraMap F L (heightPolar H (P z.val.1) (P z.val.2)))))
    (e : J ≃ I) :
    ∃ (B : LinearMap.BilinForm F (J → F)) (h : Sym2 J → F),
      (∀ i k, B (Pi.single i 1) (Pi.single k 1) = h s(i,k)) ∧
      (∀ i k, h s(i,k) = heightPolar H ((P ∘ e) i) ((P ∘ e) k)) ∧
      AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (q ((P ∘ e) i)))
        (fun z => algebraMap F L (h z))) := by
  obtain ⟨_,h,_,hp,hj⟩ := rankFineEntries P q hh hi
  let B := (Pi.basisFun F J).constr F fun i =>
    (Pi.basisFun F J).constr F fun k => h s(e i,e k)
  refine ⟨B,h ∘ Sym2.map e,?_,fun i k => hp (e i) (e k),?_⟩
  · intro i k
    rw [← Pi.basisFun_apply, ← Pi.basisFun_apply]
    simp only [B,Module.Basis.constr_basis]
    rfl
  have he := Sym2.map.injective e.injective
  have hinj : Function.Injective (Sum.map e (Sym2.map e)) := by
    rintro (i|i) (j|j) h' <;> simp [he.eq_iff] at h' ⊢ <;> exact h'
  convert hj.comp _ hinj using 1
  funext z
  cases z <;> rfl

#print axioms rankFineEntriesEquiv
end Q484.Height
