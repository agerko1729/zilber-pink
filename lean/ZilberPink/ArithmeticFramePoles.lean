import ZilberPink.ArithmeticFrameAlgebra

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Fintype G]
    {h : M.IsArithmetic} {f : M.Ω → ℂ}

private def denominators {R : Type} [CommRing R] (e : M.Ω → R →+* ℂ)
    (he : ∀ p, Good h (fun x => e x p)) (f : M.Ω → ℂ) : Ideal R where
  carrier := {q | Good h (fun x => e x q * f x)}
  zero_mem' := by simpa using Good.zero h
  add_mem' := by
    intro p q hp hq
    simpa only [mem_setOf_eq,map_add,add_mul] using Good.add hp hq
  smul_mem' := by
    intro p q hq
    simpa only [mem_setOf_eq,smul_eq_mul,map_mul,mul_assoc] using (he p).mul hq

private theorem Good.ev (h : M.IsArithmetic) (p : MvPolynomial (Fin (n+1)) K) :
    Good h (fun x => ArithmeticFrame.ev M x p) := Good.polynomial (Good.coord h) p

private theorem Regular.avoid (hf : Regular M f) (h : M.IsArithmetic) (D : Deck M G) (x : M.Ω) :
    ∃ a : M.Ω → ℂ, Good h a ∧ Good h (fun y => a y * f y) ∧ ∀ g, a (D.act g x) ≠ 0 := by
  classical
  let J := denominators (ev M) (Good.ev h) f
  let L := fun g => RingHom.ker (ev M (D.act g x))
  have hk (g) : ¬ J ≤ L g := by
    obtain ⟨p,q,hq,hp⟩ := hf (D.act g x)
    have ht : Good h (fun y => ev M y q * f y) := by
      rw [funext (fun y => (mul_comm _ _).trans (hp y).symm)]
      exact Good.ev h p
    exact fun he => hq (he ht)
  have hn := (Ideal.subset_union_prime (s := Finset.univ) (f := L) (I := J) 1 1
    (fun i _ _ _ => RingHom.ker_isPrime (ev M (D.act i x)))).not.mpr
    (fun ⟨i,_,hi⟩ => hk i hi)
  obtain ⟨q,hq,hq'⟩ := not_subset.mp hn
  exact ⟨fun y => ev M y q,Good.ev h q,hq,fun g he => hq' (mem_iUnion₂.mpr ⟨g,Finset.mem_univ _,he⟩)⟩

variable [ConnectedSpace M.Ω]

private theorem Regular.local_denominator (hf : Regular M f) (h : M.IsArithmetic) (D : Deck M G) (x : M.Ω) :
    ∃ q : Ring, evaluate M x q ≠ 0 ∧ Good h (fun y => evaluate M y q * f y) := by
  classical
  obtain ⟨a,ha,ht,he⟩ := hf.avoid h D x
  have hg (g) : Good h (fun y => a (D.act g y)) := ha.deck (D.arrow g)
  have hi : ∀ y z, M.π y = M.π z → ∏ g, a (D.act g y) = ∏ g, a (D.act g z) := by
    intro y z hy
    obtain ⟨t,rfl⟩ := D.transitive y z hy
    rw [← Equiv.prod_comp (Equiv.mulRight t)]
    exact Finset.prod_congr rfl fun g _ => congrArg a (D.mul g t y)
  obtain ⟨q,hq⟩ := (Good.prod Finset.univ hg).descends hi
  refine ⟨q,by rw [hq];exact Finset.prod_ne_zero_iff.mpr (fun g _ => he g),?_⟩
  have hu (y) : evaluate M y q * f y = (∏ g ∈ Finset.univ.erase 1, a (D.act g y)) * (a y * f y) := by
    rw [hq,← Finset.prod_erase_mul _ _ (Finset.mem_univ (1:G)),show D.act 1 y = y from D.one y,mul_assoc]
  rw [funext hu]
  exact (Good.prod _ hg).mul ht

/-- One denominator on the plane clears all poles, and it has no
zero over the base. This uses the PID property a second time. -/
theorem Regular.denominator (hf : Regular M f) (h : M.IsArithmetic) (D : Deck M G) :
    ∃ q : Ring, (∀ x, evaluate M x q ≠ 0) ∧ Good h (fun y => evaluate M y q * f y) := by
  let J := denominators (evaluate M) (Good.poly h) f
  let q := Submodule.IsPrincipal.generator J
  refine ⟨q,fun x hx => ?_,Submodule.IsPrincipal.generator_mem J⟩
  obtain ⟨p,hp,hg⟩ := hf.local_denominator h D x
  have hk : J ≤ RingHom.ker (evaluate M x) := by
    rw [← Ideal.span_singleton_generator J,Ideal.span_le,singleton_subset_iff]
    exact hx
  exact hp (hk hg)

theorem common_denominator {I : Type} [Fintype I] {u : I → M.Ω → ℂ}
    (hu : ∀ i, Regular M (u i)) (h : M.IsArithmetic) (D : Deck M G) :
    ∃ q : Ring, (∀ z ∉ P, q.eval₂ inc z ≠ 0) ∧ ∀ i, Good h (fun y => evaluate M y q * u i y) := by
  classical
  choose p hp hg using fun i => (hu i).denominator h D
  refine ⟨∏ i, p i,fun z hz => ?_,fun i => ?_⟩
  · obtain ⟨x,hx⟩ := projects M ⟨z,hz⟩
    rw [← show (M.π x).val = z from congrArg Subtype.val hx]
    change evaluate M x _ ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i x
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [map_mul,mul_assoc]
  exact (Good.poly h _).mul (hg i)

end
end ZilberPink.ArithmeticFrame
