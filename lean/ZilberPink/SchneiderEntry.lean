import ZilberPink.SchneiderRecurrence
import ZilberPink.RatioLogSiegel

/-!
# Size and vanishing of integral elliptic grid entries
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

variable {K : Type} [Field K] {L : ℕ}

def datum (a h d b x y v w : K) (r : ℕ) (i : Grid L) :=
  a^(2*L-(i.1.val+i.2.val))*flow a h d b x y v w r i.1.val 0 i.2.val 0

def row (a h d b x y v w : K) (c : Grid L → ℤ) (r : ℕ) :=
  ∑ i, (c i:K) * datum a h d b x y v w r i

theorem map_row {E : Type} [Field E] (σ : K →+* E) (a h d b x y v w : K) (c : Grid L → ℤ) (r : ℕ) :
    σ (row a h d b x y v w c r) = row (σ a) (σ h) (σ d) (σ b) (σ x) (σ y) (σ v) (σ w) c r := by
  simp only [row,datum,map_sum,map_intCast,map_mul,map_pow,map_flow]

structure Seed (K : Type) [Field K] (m : ℕ) where
  a : ℕ
  d : ℕ
  x : K
  y : K
  h : K
  b : K
  a_pos : 0 < a
  d_pos : 0 < d
  a_le : a ≤ 2^m
  d_le : d ≤ 2^m
  hx : Sized x m
  hy : Sized y m
  hh : Sized h m
  hb : Sized b m

def expense (m L r : ℕ) := 4*m*L + (5*m+3)*r

namespace Seed
variable {m N : ℕ} (F : Seed K m)

def test (c : Grid L → ℤ) (r : ℕ) : K := row (F.a:K) F.h F.d F.b F.x F.y F.x F.y c r

theorem datum_bound (hN : 2*L+2*N+6 ≤ 2^m) {r : ℕ} (hr : r ≤ N) (i : Grid L) :
    Sized (datum (F.a:K) F.h F.d F.b F.x F.y F.x F.y r i) (expense m L N) := by
  have ha := Sized.nat (K:=K) F.a_le
  have hu := flow_bound ha F.hh (Sized.nat F.d_le) F.hb F.hx F.hy F.hx F.hy hN
    (r:=r) (i:=i.1.val) (j:=0) (k:=i.2.val) (l:=0) (by have := i.1.isLt; have := i.2.isLt; omega)
  have he := (ha.pow (2*L-(i.1.val+i.2.val))).mul hu
  refine he.mono (le_trans (b:=m*(2*L)+(m*(2*L+2*N)+(3*m+3)*N)) ?_ ?_)
  · gcongr
    omega
  unfold expense
  exact le_of_eq (by ring)

theorem test_bound {c : Grid L → ℤ} {H : ℕ} (hc : ∀ i, |c i| ≤ 2^H) (hL : L*L ≤ 2^m)
    (hN : 2*L+2*N+6 ≤ 2^m) {r : ℕ} (hr : r ≤ N) :
    Sized (F.test c r) (m + (H + expense m L N)) :=
  Sized.sum (fun i => (Sized.int (hc i)).mul (F.datum_bound hN hr i)) (by simpa [Grid] using hL)

theorem exists_auxiliary [NumberField K] (hL : L*L ≤ 2^m) (hN : 2*L+2*N+6 ≤ 2^m)
    (hd : 6*Module.finrank ℚ K*N < L*L) :
    ∃ c : Grid L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ 2^(m+expense m L N+3)) ∧ ∀ r < N, F.test c r = 0 := by
  let z := fun (i : Fin N) (j : Grid L) => datum (F.a:K) F.h F.d F.b F.x F.y F.x F.y i.val j
  have hz (i : Fin N) (j : Grid L) : Sized (z i j) (m+expense m L N) :=
    (F.datum_bound hN i.isLt.le j).mono (by omega)
  obtain ⟨c,hc,hc',he⟩ := exists_small_kernel z hz
    ((show Fintype.card (Grid L) ≤ 2^m by simpa [Grid] using hL).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by simpa [Grid] using hd)
  exact ⟨c,hc,hc',fun r hr => he ⟨r,hr⟩⟩

end Seed
end
end ZilberPink.Schneider
