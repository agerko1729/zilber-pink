import ZilberPink.CMParameter
import ZilberPink.CMGeneratorIntegral

/-!
# Integral Laurent expansions with arbitrary finite pole order
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {q f g : ℂ → ℂ} {n m : ℕ} {a b : ℂ}

variable {N : ℕ}

def Laurent (N : ℕ) (f : ℂ → ℂ) : Prop := ∃ n, Expansion cusp (Q N) (cleared (Q N) n f)

theorem Term.laurent (h : Term (Q N) n f a) : Laurent N f := ⟨_,h.series⟩

namespace Laurent

theorem term (h : Laurent N f) : ∃ n a, Term (Q N) n f a := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨a,_,ht⟩ := hn.coeff
  exact ⟨n,a,hn,ht⟩

theorem congr' (h : Laurent N f) (he : f =ᶠ[cusp] g) : Laurent N g := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.congr' (he.mono fun z hz => by simp [cleared,hz])⟩

theorem const (h : a ∈ O) : Laurent N (fun _ => a) := (Term.const h).laurent

theorem neg (h : Laurent N f) : Laurent N (fun z => -f z) := by
  obtain ⟨n,c,hc⟩ := h.term
  exact hc.neg.laurent

theorem mul (h : Laurent N f) (k : Laurent N g) : Laurent N (fun z => f z * g z) := by
  obtain ⟨n,c,hc⟩ := h.term
  obtain ⟨m,d,hd⟩ := k.term
  exact (hc.mul hd).laurent

theorem pow (h : Laurent N f) (k : ℕ) : Laurent N (fun z => f z ^ k) := by
  obtain ⟨n,c,hc⟩ := h.term
  exact (hc.pow k).laurent

theorem add (h : Laurent N f) (k : Laurent N g) (hp : 0 < N) : Laurent N (fun z => f z + g z) := by
  obtain ⟨n,c,hc⟩ := h.term
  obtain ⟨m,d,hd⟩ := k.term
  have hn := hc.raise (Q_limit hp) (Q_ne _) (by omega : n < n+m+1)
  have hm := hd.raise (Q_limit hp) (Q_ne _) (by omega : m < n+m+1)
  exact (hn.add hm).laurent

theorem sub (h : Laurent N f) (k : Laurent N g) (hp : 0 < N) : Laurent N (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg hp

theorem integral (h : Laurent N f) (hf : Modular f) {j : ℂ → ℂ} {s : ℕ}
    (G : Generator (Q N) s j) {z : ℂ} (hz : 0 < z.im) (hi : j z ∈ O) : f z ∈ O := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨p,_,he⟩ := G.polynomial hf hn
  rw [← he z hz]
  let a : O := ⟨j z,hi⟩
  have hh : Polynomial.aeval (j z) p = ↑(Polynomial.eval a p) :=
    Polynomial.eval₂_at_apply (algebraMap O ℂ) a
  rw [hh]
  exact (Polynomial.eval a p).property

end Laurent

end CM
end
end ZilberPink.Legendre
