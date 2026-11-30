import Mathlib

/-
Core formalization for compactly supported eigenstates on integer lattices.
Includes finite-range obstructions, resonant-layer criteria, the explicit
35-site construction, its infinite-range hopping kernel, and Fourier-symbol
lemmas for the unique-resonance obstruction.

The verification record is in docs/VERIFICATION.md.
-/

open scoped BigOperators

namespace NoCLS

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- A finite set containing every nonzero value of the wavefunction. -/
def FiniteSupport {d : ℕ} (ψ : Lattice d → ℂ) : Prop :=
  ∃ S : Finset (Lattice d), ∀ x, ψ x ≠ 0 → x ∈ S

/-- Pointwise equation on the entire infinite lattice. -/
def EigenEquation {d : ℕ} (A : Finset (Lattice d))
    (t V ψ : Lattice d → ℂ) (E : ℂ) : Prop :=
  ∀ x, V x * ψ x + (∑ a ∈ A, t a * ψ (x - a)) = E * ψ x

/-- Either the standard lexicographic order or its reflection. -/
def key {d : ℕ} (rev : Bool) (x : Lattice d) : Lex (Lattice d) :=
  toLex (fun i => if rev then -x i else x i)

lemma key_injective {d : ℕ} (rev : Bool) :
    Function.Injective (key (d := d) rev) := by
  intro x y h
  funext i
  have hi := congrArg (fun p : Lex (Lattice d) => ofLex p i) h
  change (if rev then -x i else x i) = (if rev then -y i else y i) at hi
  cases rev <;> simp at hi <;> omega

/-- Strict comparison is preserved by translating both arguments. -/
lemma key_move {d : ℕ} (rev : Bool) (x a b : Lattice d)
    (h : key rev a < key rev b) : key rev x < key rev (x + b - a) := by
  change (∃ i : Fin d,
    (∀ j : Fin d, j < i →
      (if rev then -a j else a j) = (if rev then -b j else b j)) ∧
    (if rev then -a i else a i) < (if rev then -b i else b i)) at h
  obtain ⟨i, heq, hlt⟩ := h
  change (∃ i : Fin d,
    (∀ j : Fin d, j < i →
      (if rev then -x j else x j) =
      (if rev then -(x j + b j - a j) else x j + b j - a j)) ∧
    (if rev then -x i else x i) <
      (if rev then -(x i + b i - a i) else x i + b i - a i))
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    have h := heq j hj
    cases rev <;> simp at h ⊢ <;> omega
  · cases rev <;> simp at hlt ⊢ <;> omega

lemma key_orientation {d : ℕ} (a : Lattice d) (ha : a ≠ 0) :
    ∃ rev : Bool, key rev (0 : Lattice d) < key rev a := by
  have hn : key false (0 : Lattice d) ≠ key false a := by
    intro h
    exact ha ((key_injective false h).symm)
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    change (∃ i : Fin d, (∀ j : Fin d, j < i → a j = 0) ∧ a i < 0) at h
    obtain ⟨i, heq, hlt⟩ := h
    change (∃ i : Fin d, (∀ j : Fin d, j < i → -(0 : ℤ) = -a j) ∧
      -(0 : ℤ) < -a i)
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      rw [heq j hj]
    · omega

/-- Full finite-range theorem. No nonzero finitely supported solution. -/
theorem no_compact_eigenstate {d : ℕ}
    (A : Finset (Lattice d)) (t V ψ : Lattice d → ℂ) (E : ℂ)
    (hA : A.Nonempty) (ha : ∀ a ∈ A, a ≠ 0)
    (ht : ∀ a ∈ A, t a ≠ 0)
    (hfin : FiniteSupport ψ) (heig : EigenEquation A t V ψ E) :
    ψ = 0 := by
  classical
  by_contra hn
  have hx : ∃ x, ψ x ≠ 0 := by
    by_contra h
    apply hn
    funext x
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨B, hB⟩ := hfin
  let S := B.filter (fun x => ψ x ≠ 0)
  have memS (x : Lattice d) : x ∈ S ↔ ψ x ≠ 0 := by
    simp only [S, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB x h, h⟩⟩
  have hS : S.Nonempty := ⟨x, (memS x).2 hx⟩
  obtain ⟨a, ham⟩ := hA
  obtain ⟨rev, hpos⟩ := key_orientation a (ha a ham)
  obtain ⟨a₀, ha₀, hmaxA⟩ := Finset.exists_max_image A (key rev) ⟨a, ham⟩
  obtain ⟨x₀, hx₀, hmaxS⟩ := Finset.exists_max_image S (key rev) hS
  have hpos₀ : key rev (0 : Lattice d) < key rev a₀ :=
    lt_of_lt_of_le hpos (hmaxA a ham)
  let y := x₀ + a₀
  have hylt : key rev x₀ < key rev y := by
    simpa [y] using key_move rev x₀ 0 a₀ hpos₀
  have zero_out (z : Lattice d) (hz : key rev x₀ < key rev z) : ψ z = 0 := by
    by_contra h
    exact (not_lt_of_ge (hmaxS z ((memS z).2 h))) hz
  have hy : ψ y = 0 := zero_out y hylt
  have other (b : Lattice d) (hb : b ∈ A) (hne : b ≠ a₀) :
      t b * ψ (y - b) = 0 := by
    have hne' : key rev b ≠ key rev a₀ := fun h => hne (key_injective rev h)
    have hlt : key rev b < key rev a₀ := lt_of_le_of_ne (hmaxA b hb) hne'
    have hz : key rev x₀ < key rev (y - b) := by
      simpa [y] using key_move rev x₀ b a₀ hlt
    rw [zero_out (y - b) hz, mul_zero]
  have hsum : (∑ b ∈ A, t b * ψ (y - b)) = t a₀ * ψ (y - a₀) := by
    exact Finset.sum_eq_single_of_mem a₀ ha₀ other
  have hh := heig y
  simp only [hy, mul_zero, zero_add, hsum] at hh
  have hy' : y - a₀ = x₀ := by simp [y]
  rw [hy'] at hh
  exact (mul_ne_zero (ht a₀ ha₀) ((memS x₀).1 hx₀)) hh

#print axioms NoCLS.no_compact_eigenstate

end NoCLS

open scoped BigOperators

namespace CLSAudit

noncomputable def sign (u : ZMod 2) : ℂ := if u = 0 then 1 else -1

lemma sign_ne_zero (u : ZMod 2) : sign u ≠ 0 := by
  unfold sign
  split <;> norm_num

lemma double_zero (u : ZMod 2) : u + u = 0 := by
  fin_cases u <;> decide

lemma opposite_sign (u v : ZMod 2) (h : u ≠ v) : sign u + sign v = 0 := by
  have hcases (w : ZMod 2) : w = 0 ∨ w = 1 := by
    fin_cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hcases u with hu | hu <;> rcases hcases v with hv | hv
  · exact (h (hu.trans hv.symm)).elim
  · simp [sign, hu, hv, h10] <;> ring
  · simp [sign, hu, hv, h10] <;> ring
  · exact (h (hu.trans hv.symm)).elim

/-- A finite support container and the exact convolution equation on the whole group.
    No convergence premise is needed since the wavefunction has finite support. -/
def EigenOnSupport {G : Type*} [AddCommGroup G] (S : Finset G)
    (t V ψ : G → ℂ) (E : ℂ) : Prop :=
  ∀ y, (∑ r ∈ S, t (y - r) * ψ r) = (E - V y) * ψ y

/-- A support point with no nontrivial midpoint decomposition is resonant.
    The proof does not assume summability, Hermiticity or finite-range hopping. -/
theorem extremal_lock {G : Type*} [AddCommGroup G]
    (S : Finset G) (p : G →+ ZMod 2) (t V ψ : G → ℂ) (E : ℂ)
    (x : G) (hx : x ∈ S) (hψ : ψ x ≠ 0)
    (hout : ∀ y, y ∉ S → ψ y = 0)
    (hodd : ∀ a, p a = 0 → t a = 0)
    (heig : EigenOnSupport S t V ψ E)
    (hmid : ∀ s ∈ S, x + x - s ∈ S → s = x) : V x = E := by
  classical
  let f (s r : G) : ℂ := (sign (p s) * ψ s) * (t (x + x - s - r) * ψ r)
  let F : ℂ := ∑ s ∈ S, ∑ r ∈ S, f s r
  have hpair (s r : G) : f s r + f r s = 0 := by
    have harg : x + x - s - r = x + x - r - s := by abel
    by_cases h : p s = p r
    · have hzero : p (x + x - s - r) = 0 := by
        rw [map_sub, map_sub, map_add, h, double_zero (p x), sub_sub, double_zero (p r), sub_zero]
      have ht : t (x + x - s - r) = 0 := hodd _ hzero
      have ht' : t (x + x - r - s) = 0 := by rw [← harg, ht]
      simp [f, ht, ht']
    · calc
        f s r + f r s = (sign (p s) + sign (p r)) * ψ s * ψ r *
            t (x + x - s - r) := by
          dsimp [f]
          rw [← harg]
          ring
        _ = 0 := by rw [opposite_sign _ _ h]; simp
  have hswap : (∑ s ∈ S, ∑ r ∈ S, f r s) = F := by
    dsimp [F]
    rw [Finset.sum_comm]
  have hsum : F + F = 0 := by
    calc
      F + F = ∑ s ∈ S, ∑ r ∈ S, (f s r + f r s) := by
        simp only [Finset.sum_add_distrib, hswap] <;> rfl
      _ = 0 := by simp [hpair]
  have hF : F = 0 := by
    have h2 : (2 : ℂ) * F = 0 := by simpa [two_mul] using hsum
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsingle (s : G) (hs : s ∈ S) (hne : s ≠ x) :
      (sign (p s) * ψ s) * ((E - V (x + x - s)) * ψ (x + x - s)) = 0 := by
    have hnot : x + x - s ∉ S := fun h => hne (hmid s hs h)
    rw [hout _ hnot]
    simp
  have hcollapse : F = (sign (p x) * ψ x) * ((E - V x) * ψ x) := by
    calc
      F = ∑ s ∈ S, (sign (p s) * ψ s) * ((E - V (x + x - s)) * ψ (x + x - s)) := by
        dsimp [F]
        apply Finset.sum_congr rfl
        intro s hs
        dsimp [f]
        rw [← Finset.mul_sum, heig (x + x - s)]
      _ = (sign (p x) * ψ x) * ((E - V x) * ψ x) := by
        rw [Finset.sum_eq_single_of_mem x hx hsingle]
        simp
  have hh : (sign (p x) * ψ x) * ((E - V x) * ψ x) = 0 := hcollapse.symm.trans hF
  have hz : (E - V x) * ψ x = 0 :=
    (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (sign_ne_zero _) hψ)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hψ)).symm

/-- An integer exposing functional supplies the midpoint hypothesis. -/
theorem unique_max_lock {G : Type*} [AddCommGroup G]
    (S : Finset G) (p : G →+ ZMod 2) (l : G →+ ℤ)
    (t V ψ : G → ℂ) (E : ℂ) (x : G) (hx : x ∈ S) (hψ : ψ x ≠ 0)
    (hout : ∀ y, y ∉ S → ψ y = 0)
    (hodd : ∀ a, p a = 0 → t a = 0)
    (heig : EigenOnSupport S t V ψ E)
    (hmax : ∀ s ∈ S, s ≠ x → l s < l x) : V x = E := by
  apply extremal_lock S p t V ψ E x hx hψ hout hodd heig
  intro s hs hr
  by_contra hne
  have hslt := hmax s hs hne
  have hrle : l (x + x - s) ≤ l x := by
    by_cases h : x + x - s = x
    · rw [h]
    · exact le_of_lt (hmax _ hr h)
  rw [map_sub, map_add] at hrle
  omega

/-- Cleared polynomial identity for the 35-site counterexample.
    P and Q are X^3 times the state and its onsite product; D is X^2 times
    the denominator and X*N is X^2 times the numerator. -/
theorem counterexample_polynomial (a X : ℂ) :
    X * (a * (X^2 + 1)) *
      (-2*a^3 + 2*a^2*X - 3*a*X^2 + (3+2*a^2)*X^3 +
        3*a*X^4 + 2*a^2*X^5 + 2*a^3*X^6) +
    ((3/2 : ℂ)*X^2 + a^2*(X^4+X^2+1)) *
      (2*a^2*X - 2*a*X^2 - 2*a*X^4 - 2*a^2*X^5) = 0 := by
  ring

#print axioms CLSAudit.extremal_lock
#print axioms CLSAudit.unique_max_lock
#print axioms CLSAudit.counterexample_polynomial

end CLSAudit

/- Resonant-layer and Hermitian-symmetry extensions. -/

namespace CLSAudit

abbrev Lat (d : ℕ) := NoCLS.Lattice d

def realPoint {d : ℕ} (x : Lat d) : Fin d → ℝ := fun i => (x i : ℝ)

/-- Every vertex of the real convex hull of the actual finite support is resonant. -/
theorem convex_vertex_lock {d : ℕ} (S : Finset (Lat d))
    (p : Lat d →+ ZMod 2) (t V ψ : Lat d → ℂ) (E : ℂ)
    (x : Lat d) (hx : x ∈ S) (hψ : ψ x ≠ 0)
    (hout : ∀ y, y ∉ S → ψ y = 0)
    (hodd : ∀ a, p a = 0 → t a = 0)
    (heig : EigenOnSupport S t V ψ E)
    (hv : realPoint x ∈ Set.extremePoints ℝ
      (convexHull ℝ (realPoint '' (↑S : Set (Lat d))))) : V x = E := by
  apply extremal_lock S p t V ψ E x hx hψ hout hodd heig
  intro s hs hr
  have hs' : realPoint s ∈ convexHull ℝ (realPoint '' (↑S : Set (Lat d))) :=
    subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  have hr' : realPoint (x+x-s) ∈ convexHull ℝ (realPoint '' (↑S : Set (Lat d))) :=
    subset_convexHull ℝ _ ⟨x+x-s, hr, rfl⟩
  have hmid : midpoint ℝ (realPoint s) (realPoint (x+x-s)) = realPoint x := by
    rw [midpoint_eq_smul_add]
    funext i
    change (⅟ (2 : ℝ)) * ((s i : ℝ) + ((x i + x i - s i : ℤ) : ℝ)) = (x i : ℝ)
    norm_num [invOf_eq_inv, Int.cast_add, Int.cast_sub] <;> ring
  have hseg : realPoint x ∈ openSegment ℝ (realPoint s) (realPoint (x+x-s)) := by
    rw [← hmid]
    exact midpoint_mem_openSegment _ _
  have hh := (mem_extremePoints.mp hv).2 _ hs' _ hr' hseg
  funext i
  have hi := congrFun hh.1 i
  change (s i : ℝ) = (x i : ℝ) at hi
  exact_mod_cast hi

/-- Select a point that maximizes the layer coordinate and then the lexicographic key.
    Its midpoint cannot be generated by any other pair in S. -/
lemma layer_max_midpoint {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (hS : S.Nonempty) :
    ∃ x ∈ S, (∀ s ∈ S, l s ≤ l x) ∧
      (∀ s ∈ S, x+x-s ∈ S → s=x) := by
  classical
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S l hS
  let U := S.filter (fun s => l s = l b)
  have hU : U.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨x, hx, hk⟩ := Finset.exists_max_image U (NoCLS.key false) hU
  have hx' : x ∈ S ∧ l x = l b := Finset.mem_filter.mp hx
  have hmax' (s : Lat d) (hs : s ∈ S) : l s ≤ l x := by
    rw [hx'.2]
    exact hmax s hs
  refine ⟨x, hx'.1, hmax', ?_⟩
  intro s hs hr
  have hsle := hmax' s hs
  have hrle := hmax' (x+x-s) hr
  rw [map_sub, map_add] at hrle
  have hsl : l s = l x := by omega
  have hrl : l (x+x-s) = l x := by rw [map_sub, map_add]; omega
  have hsu : s ∈ U := Finset.mem_filter.mpr ⟨hs, hsl.trans hx'.2⟩
  have hru : x+x-s ∈ U := Finset.mem_filter.mpr ⟨hr, hrl.trans hx'.2⟩
  by_contra hne
  have hkey : NoCLS.key false s < NoCLS.key false x :=
    lt_of_le_of_ne (hk s hsu) (fun h => hne (NoCLS.key_injective false h))
  exact (not_lt_of_ge (hk _ hru)) (NoCLS.key_move false x s x hkey)

/-- Both extreme layer coordinates must be resonant. -/
theorem layer_extremes_resonant {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (p : Lat d →+ ZMod 2)
    (t V ψ : Lat d → ℂ) (E : ℂ)
    (hS : S.Nonempty) (hnz : ∀ x ∈ S, ψ x ≠ 0)
    (hout : ∀ x, x ∉ S → ψ x = 0)
    (hodd : ∀ a, p a = 0 → t a = 0)
    (heig : EigenOnSupport S t V ψ E) :
    ∃ lo ∈ S, ∃ hi ∈ S, V lo = E ∧ V hi = E ∧
      (∀ x ∈ S, l lo ≤ l x ∧ l x ≤ l hi) := by
  obtain ⟨hi, hhi, hmax, hmidhi⟩ := layer_max_midpoint S l hS
  obtain ⟨lo, hlo, hmin, hmidlo⟩ := layer_max_midpoint S (-l) hS
  refine ⟨lo, hlo, hi, hhi,
    extremal_lock S p t V ψ E lo hlo (hnz lo hlo) hout hodd heig hmidlo,
    extremal_lock S p t V ψ E hi hhi (hnz hi hhi) hout hodd heig hmidhi, ?_⟩
  intro x hx
  have hh := hmin x hx
  change -l x ≤ -l lo at hh
  exact ⟨by omega, hmax x hx⟩

/-- Layer confinement, without summability or a hypothesis on Hermiticity.
    The unique resonant layer does not have to be the zero layer. -/
theorem unique_resonant_layer {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (p : Lat d →+ ZMod 2)
    (t ψ : Lat d → ℂ) (W : ℤ → ℂ) (E : ℂ) (z0 : ℤ)
    (hS : S.Nonempty) (hnz : ∀ x ∈ S, ψ x ≠ 0)
    (hout : ∀ x, x ∉ S → ψ x = 0)
    (hodd : ∀ a, p a = 0 → t a = 0)
    (heig : EigenOnSupport S t (fun x => W (l x)) ψ E)
    (hres : ∀ z, W z = E → z = z0) :
    (∀ x ∈ S, l x = z0) ∧
      (∀ y, ∑ r ∈ S, t (y-r) * ψ r = 0) := by
  obtain ⟨lo, hlo, hi, hhi, hElo, hEhi, hbounds⟩ :=
    layer_extremes_resonant S l p t (fun x => W (l x)) ψ E hS hnz hout hodd heig
  have hzl := hres _ hElo
  have hzh := hres _ hEhi
  have hlayer (x : Lat d) (hx : x ∈ S) : l x = z0 := by
    have h := hbounds x hx
    omega
  refine ⟨hlayer, ?_⟩
  intro y
  rw [heig y]
  by_cases hy : y ∈ S
  · have hv : W (l y) = E := by rw [hlayer y hy, ← hzl]; exact hElo
    change (E - W (l y)) * ψ y = 0
    rw [hv, sub_self, zero_mul]
  · rw [hout y hy, mul_zero]

/-- Algebraic Hermitian autocorrelation at an extremal difference.
    E and V are expressed as complex numbers fixed by conjugation. -/
theorem hermitian_difference_lock {G : Type*} [AddCommGroup G]
    (S : Finset G) (t V ψ : G → ℂ) (E : ℂ) (u v : G)
    (hu : u ∈ S) (hv : v ∈ S) (hpu : ψ u ≠ 0) (hpv : ψ v ≠ 0)
    (hout : ∀ x, x ∉ S → ψ x = 0)
    (hherm : ∀ a, star (t a) = t (-a))
    (hrealV : ∀ x, star (V x) = V x) (hrealE : star E = E)
    (heig : EigenOnSupport S t V ψ E)
    (hdiff : ∀ a ∈ S, ∀ b ∈ S, a-b = u-v → a=u ∧ b=v) : V u = V v := by
  classical
  let q (x : G) : ℂ := (E - V x) * ψ x
  let w : G := u-v
  have hq (x : G) : q x = ∑ r ∈ S, t (x-r) * ψ r := (heig x).symm
  have hqout (x : G) (hx : x ∉ S) : q x = 0 := by simp [q, hout x hx]
  have hcorr : (∑ b ∈ S, q (w+b) * star (ψ b)) =
      ∑ a ∈ S, ψ a * star (q (a-w)) := by
    calc
      (∑ b ∈ S, q (w+b) * star (ψ b)) =
          ∑ b ∈ S, ∑ a ∈ S, t (w+b-a) * ψ a * star (ψ b) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hq, Finset.sum_mul]
      _ = ∑ a ∈ S, ∑ b ∈ S, ψ a * star (t (a-w-b) * ψ b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        have he : -(a-w-b) = w+b-a := by abel
        rw [star_mul, hherm, he]
        ring
      _ = ∑ a ∈ S, ψ a * star (q (a-w)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hq, star_sum, Finset.mul_sum]
  have hleft (b : G) (hb : b ∈ S) (hne : b ≠ v) :
      q (w+b) * star (ψ b) = 0 := by
    have hnot : w+b ∉ S := by
      intro hh
      have he : w+b-b = u-v := by simp [w]
      exact hne (hdiff _ hh b hb he).2
    rw [hqout _ hnot, zero_mul]
  have hright (a : G) (ha : a ∈ S) (hne : a ≠ u) :
      ψ a * star (q (a-w)) = 0 := by
    have hnot : a-w ∉ S := by
      intro hh
      have he : a-(a-w) = u-v := by simp [w]
      exact hne (hdiff a ha _ hh he).1
    rw [hqout _ hnot, star_zero, mul_zero]
  rw [Finset.sum_eq_single_of_mem v hv hleft,
      Finset.sum_eq_single_of_mem u hu hright] at hcorr
  have h1 : w+v = u := by simp [w]
  have h2 : u-w = v := by simp [w]
  rw [h1, h2] at hcorr
  simp only [q, star_mul, star_sub, hrealV, hrealE] at hcorr
  have hprod : (V v - V u) * (ψ u * star (ψ v)) = 0 := by
    linear_combination hcorr
  have hstar : star (ψ v) ≠ 0 := by simpa using hpv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hpu hstar))).symm

/-- Select extremal endpoints for a given layer, with a common lexicographic tie break. -/
lemma layer_difference_endpoints {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (hS : S.Nonempty) :
    ∃ u ∈ S, ∃ v ∈ S,
      (∀ x ∈ S, l v ≤ l x ∧ l x ≤ l u) ∧
      (∀ a ∈ S, ∀ b ∈ S, a-b=u-v → a=u ∧ b=v) := by
  classical
  obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image S l hS
  obtain ⟨g, hg, hmin⟩ := Finset.exists_max_image S (-l) hS
  let U := S.filter (fun x => l x = l h)
  let L := S.filter (fun x => l x = l g)
  obtain ⟨u, hu, huk⟩ := Finset.exists_max_image U (NoCLS.key false)
    (show U.Nonempty from ⟨h, Finset.mem_filter.mpr ⟨hh,rfl⟩⟩)
  obtain ⟨v, hv, hvk⟩ := Finset.exists_max_image L (fun x => NoCLS.key false (-x))
    (show L.Nonempty from ⟨g, Finset.mem_filter.mpr ⟨hg,rfl⟩⟩)
  have hu' : u ∈ S ∧ l u = l h := Finset.mem_filter.mp hu
  have hv' : v ∈ S ∧ l v = l g := Finset.mem_filter.mp hv
  have bounds (x : Lat d) (hx : x ∈ S) : l v ≤ l x ∧ l x ≤ l u := by
    have hm := hmin x hx
    change -l x ≤ -l g at hm
    rw [hu'.2, hv'.2]
    exact ⟨by omega, hmax x hx⟩
  refine ⟨u, hu'.1, v, hv'.1, bounds, ?_⟩
  intro a ha b hb hab
  have hab' := congrArg l hab
  simp only [map_sub] at hab'
  have ha' := bounds a ha
  have hb' := bounds b hb
  have hau : l a = l u := by omega
  have hbv : l b = l v := by omega
  have hAU : a ∈ U := Finset.mem_filter.mpr ⟨ha, hau.trans hu'.2⟩
  have hBL : b ∈ L := Finset.mem_filter.mpr ⟨hb, hbv.trans hv'.2⟩
  have hA : a = u := by
    by_contra hne
    have hlt : NoCLS.key false a < NoCLS.key false u :=
      lt_of_le_of_ne (huk a hAU) (fun h => hne (NoCLS.key_injective false h))
    have hlt' := NoCLS.key_move false (-v) a u hlt
    have he : -v+u-a = -b := by
      calc
        -v+u-a = (u-v)-a := by abel
        _ = (a-b)-a := by rw [hab]
        _ = -b := by abel
    rw [he] at hlt'
    exact (not_lt_of_ge (hvk b hBL)) hlt'
  refine ⟨hA, ?_⟩
  rw [hA] at hab
  exact (sub_right_inj.mp hab)

/-- The Hermitian injective-layer result, through the exact confinement step. -/
theorem hermitian_injective_layer {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (t ψ : Lat d → ℂ) (W : ℤ → ℂ) (E : ℂ)
    (hS : S.Nonempty) (hnz : ∀ x ∈ S, ψ x ≠ 0)
    (hout : ∀ x, x ∉ S → ψ x = 0)
    (hherm : ∀ a, star (t a) = t (-a))
    (hrealW : ∀ z, star (W z) = W z) (hrealE : star E = E)
    (hinj : Function.Injective W)
    (heig : EigenOnSupport S t (fun x => W (l x)) ψ E) :
    ∃ z : ℤ, (∀ x ∈ S, l x = z) ∧
      (∀ y, ∑ r ∈ S, t (y-r) * ψ r = (E-W z)*ψ y) := by
  obtain ⟨u, hu, v, hv, hb, hd⟩ := layer_difference_endpoints S l hS
  have hE := hermitian_difference_lock S t (fun x => W (l x)) ψ E u v
    hu hv (hnz u hu) (hnz v hv) hout hherm (fun x => hrealW (l x)) hrealE heig hd
  have huv : l u = l v := hinj hE
  have hl (x : Lat d) (hx : x ∈ S) : l x = l u := by
    have hh := hb x hx
    omega
  refine ⟨l u, hl, ?_⟩
  intro y
  rw [heig y]
  by_cases hy : y ∈ S
  · change (E-W (l y))*ψ y = (E-W (l u))*ψ y
    rw [hl y hy]
  · simp [hout y hy]

#print axioms CLSAudit.convex_vertex_lock
#print axioms CLSAudit.layer_extremes_resonant
#print axioms CLSAudit.unique_resonant_layer
#print axioms CLSAudit.hermitian_difference_lock
#print axioms CLSAudit.hermitian_injective_layer

end CLSAudit
namespace CLSKernel

/-- Finite convolution, defined on every site, not a finite-volume truncation. -/
def conv {G R : Type*} [AddCommGroup G] [CommRing R]
    (B : Finset G) (c f : G → R) (x : G) : R :=
  ∑ b ∈ B, c b * f (x-b)

lemma conv_add {G : Type*} [AddCommGroup G] (B : Finset G)
    (c f g : G → ℂ) (x : G) :
    conv B c (fun y => f y + g y) x = conv B c f x + conv B c g x := by
  simp [conv, mul_add, Finset.sum_add_distrib]

lemma conv_scale {G : Type*} [AddCommGroup G] (B : Finset G)
    (c f : G → ℂ) (a : ℂ) (x : G) :
    conv B c (fun y => a * f y) x = a * conv B c f x := by
  simp only [conv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

lemma conv_commute {G : Type*} [AddCommGroup G] (B S : Finset G)
    (c p f : G → ℂ) (x : G) :
    conv B c (conv S p f) x = conv S p (conv B c f) x := by
  simp only [conv, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro b hb
  have h : x-b-s = x-s-b := by abel
  rw [h]
  ring

lemma conv_bound {G : Type*} [AddCommGroup G] (B : Finset G)
    (c f : G → ℂ) (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M) (x : G) :
    ‖conv B c f x‖ ≤ (∑ b ∈ B, ‖c b‖) * M := by
  calc
    ‖conv B c f x‖ ≤ ∑ b ∈ B, ‖c b‖ * M := by
      apply norm_sum_le_of_le
      intro b hb
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf (x-b)) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- A strictly diagonally dominant finite convolution has no bounded null vector. -/
theorem dominant_injective {G : Type*} [AddCommGroup G] (B : Finset G)
    (c f : G → ℂ) (a : ℝ)
    (hdom : (∑ b ∈ B, ‖c b‖) < a)
    (hbd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hzero : ∀ x, (a : ℂ)*f x + conv B c f x = 0) : f = 0 := by
  let A : Set ℝ := Set.range (fun x : G => ‖f x‖)
  let M : ℝ := sSup A
  have hA : A.Nonempty := ⟨‖f 0‖, ⟨0,rfl⟩⟩
  obtain ⟨C,hC⟩ := hbd
  have hB : BddAbove A := ⟨C, by rintro z ⟨x,rfl⟩; exact hC x⟩
  have hM (x : G) : ‖f x‖ ≤ M := le_csSup hB ⟨x,rfl⟩
  have hMn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have ha : 0 < a := lt_of_le_of_lt (Finset.sum_nonneg (fun b hb => norm_nonneg (c b))) hdom
  have hpoint (x : G) : ‖f x‖ ≤ ((∑ b ∈ B, ‖c b‖) * M) / a := by
    apply (le_div_iff₀ ha).2
    have he : (a : ℂ) * f x = -conv B c f x := eq_neg_of_add_eq_zero_left (hzero x)
    have hn := congrArg norm he
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le] at hn
    rw [mul_comm, hn]
    exact conv_bound B c f M hM x
  have hsup : M ≤ ((∑ b ∈ B, ‖c b‖) * M) / a := by
    apply csSup_le hA
    rintro z ⟨x,rfl⟩
    exact hpoint x
  have hh := (le_div_iff₀ ha).1 hsup
  have hM0 : M = 0 := by
    by_contra hne
    have hpos : 0 < M := lt_of_le_of_ne hMn (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_right hdom hpos
    linarith
  funext x
  have hx := hM x
  rw [hM0] at hx
  exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))

/-- Transfer from a finite numerator/denominator identity to the full infinite-lattice equation.
    This theorem does not assert the existence of t: that is a separate analytic task. -/
theorem rational_kernel_transfer {G : Type*} [AddCommGroup G]
    (B S : Finset G) (c p q n t : G → ℂ) (a : ℝ)
    (hdom : (∑ b ∈ B, ‖c b‖) < a)
    (htbd : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C)
    (hqbd : ∃ C : ℝ, ∀ x, ‖q x‖ ≤ C)
    (hker : ∀ x, (a : ℂ)*t x + conv B c t x = n x)
    (hcert : ∀ x, (a : ℂ)*q x + conv B c q x + conv S p n x = 0) :
    ∀ x, conv S p t x + q x = 0 := by
  let f : G → ℂ := fun x => conv S p t x + q x
  have hbd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    obtain ⟨M,hM⟩ := htbd
    obtain ⟨N,hN⟩ := hqbd
    refine ⟨(∑ b ∈ S, ‖p b‖)*M + N, ?_⟩
    intro x
    exact (norm_add_le _ _).trans (add_le_add (conv_bound S p t M hM x) (hN x))
  have hzero (x : G) : (a : ℂ)*f x + conv B c f x = 0 := by
    have hk : (a : ℂ)*conv S p t x + conv B c (conv S p t) x = conv S p n x := by
      rw [conv_commute, ← conv_scale, ← conv_add]
      apply Finset.sum_congr rfl
      intro b hb
      change p b * ((a : ℂ) * t (x-b) + conv B c t (x-b)) = p b * n (x-b)
      rw [hker (x-b)]
    dsimp [f]
    rw [conv_add, mul_add]
    linear_combination hk + hcert x
  have hz := dominant_injective B c f a hdom hbd hzero
  intro x
  exact congrFun hz x

#print axioms CLSKernel.dominant_injective
#print axioms CLSKernel.rational_kernel_transfer
end CLSKernel

namespace CLSKernel

noncomputable def iterateKernel {G : Type*} [AddCommGroup G]
    (B : Finset G) (c b : G → ℂ) : ℕ → G → ℂ
  | 0 => b
  | j+1 => conv B c (iterateKernel B c b j)

/-- Existence of a bounded solution of t = b + Kt, for a finite kernel K
    with absolute coefficient sum < 1. This is a pointwise Neumann series. -/
theorem neumann_kernel {G : Type*} [AddCommGroup G]
    (B : Finset G) (c b : G → ℂ) (r M : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 0 ≤ M)
    (hc : (∑ j ∈ B, ‖c j‖) ≤ r) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ t : G → ℂ, (∀ x, ‖t x‖ ≤ ∑' j : ℕ, M*r^j) ∧
      (∀ x, t x = b x + conv B c t x) := by
  let f := iterateKernel B c b
  have hbound (j : ℕ) (x : G) : ‖f j x‖ ≤ M*r^j := by
    induction j generalizing x with
    | zero => simpa [f, iterateKernel] using hb x
    | succ j ih =>
      change ‖conv B c (f j) x‖ ≤ M*r^(j+1)
      calc
        _ ≤ (∑ a ∈ B, ‖c a‖) * (M*r^j) := conv_bound B c (f j) _ ih x
        _ ≤ r*(M*r^j) := mul_le_mul_of_nonneg_right hc (mul_nonneg hM (pow_nonneg hr0 _))
        _ = _ := by rw [pow_succ]; ring
  have hs : Summable (fun j : ℕ => M*r^j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left M
  have hf (x : G) : Summable (fun j => f j x) := hs.of_norm_bounded (fun j => hbound j x)
  let t : G → ℂ := fun x => ∑' j, f j x
  refine ⟨t, fun x => tsum_of_norm_bounded hs.hasSum (fun j => hbound j x), ?_⟩
  intro x
  have hswap : (∑' j : ℕ, conv B c (f j) x) = conv B c t x := by
    unfold conv
    rw [Summable.tsum_finsetSum (fun a ha => (hf (x-a)).mul_left (c a))]
    apply Finset.sum_congr rfl
    intro a ha
    rw [tsum_mul_left]
  change (∑' j, f j x) = b x + conv B c t x
  rw [(hf x).tsum_eq_zero_add]
  change b x + (∑' j : ℕ, conv B c (f j) x) = _
  rw [hswap]

#print axioms CLSKernel.neumann_kernel
end CLSKernel
namespace CLS35
open CLSKernel
abbrev Site := ℤ × ℤ
/-- All integer tables are scaled versions of the original a(k) model:
    A=19998+Y+Y⁻¹, L=20000, Dbar=L² D, Nbar=L² N,
    Pbar=3 L³ P and Qbar=3 L³ WP. -/
def support35 : Finset Site := {(-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-3, 3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (3, -3), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3)}
def offSites : Finset Site := {(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (0, -2), (0, -1), (0, 1), (0, 2), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2)}
def numSites : Finset Site := {(-1, -1), (-1, 0), (-1, 1), (1, -1), (1, 0), (1, 1)}

def d0 : ℤ := 999920006
def rawTable (x : Site) : ℤ :=
  if x = (-3, -3) ∨ x = (-3, 3) then (-2) else
  if x = (-3, -2) ∨ x = (-3, 2) then (-119988) else
  if x = (-3, -1) ∨ x = (-3, 1) then (-2399520030) else
  if x = (-3, 0) then (-15995200719960) else
  if x = (-2, -2) ∨ x = (-2, 2) ∨ x = (0, -2) ∨ x = (0, 2) ∨ x = (2, -2) ∨ x = (2, 2) then 40000 else
  if x = (-2, -1) ∨ x = (-2, 1) ∨ x = (0, -1) ∨ x = (0, 1) ∨ x = (2, -1) ∨ x = (2, 1) then 1599840000 else
  if x = (-2, 0) ∨ x = (2, 0) then 15996800240000 else
  if x = (-1, -1) ∨ x = (-1, 1) then (-1200000000) else
  if x = (-1, 0) then (-23997600000000) else
  if x = (0, 0) then 39996800240000 else
  if x = (1, -1) ∨ x = (1, 1) then 1200000000 else
  if x = (1, 0) then 23997600000000 else
  if x = (3, -3) ∨ x = (3, 3) then 2 else
  if x = (3, -2) ∨ x = (3, 2) then 119988 else
  if x = (3, -1) ∨ x = (3, 1) then 2399520030 else
  if x = (3, 0) then 15995200719960 else
  0
def offTable (x : Site) : ℤ :=
  if x = (-2, -2) ∨ x = (-2, 2) ∨ x = (0, -2) ∨ x = (0, 2) ∨ x = (2, -2) ∨ x = (2, 2) then 1 else
  if x = (-2, -1) ∨ x = (-2, 1) ∨ x = (0, -1) ∨ x = (0, 1) ∨ x = (2, -1) ∨ x = (2, 1) then 39996 else
  if x = (-2, 0) ∨ x = (2, 0) then 399920006 else
  0
def numTable (x : Site) : ℤ :=
  if x = (-1, -1) ∨ x = (-1, 1) ∨ x = (1, -1) ∨ x = (1, 1) then 20000 else
  if x = (-1, 0) ∨ x = (1, 0) then 399960000 else
  0

def rawP (x : Site) : ℤ := if x ∈ support35 then rawTable x else 0
def di (x : Site) : ℤ := if x ∈ offSites then offTable x else 0
def ni (x : Site) : ℤ := if x ∈ numSites then numTable x else 0
/-- Three times the physical onsite potential. -/
def w3 (z : ℤ) : ℤ :=
  if z = 1 then -2 else if z = -1 then 2 else
  if z = 2 then -3 else if z = -2 then 3 else
  if 4 ≤ z then 3*(100+z*z) else if z ≤ -4 then -3*(100+z*z) else 0

def pi (x : Site) : ℤ := 3 * rawP x
def qi (x : Site) : ℤ := w3 x.1 * rawP x

noncomputable def ψ (x : Site) : ℂ := (pi x : ℂ)
noncomputable def q (x : Site) : ℂ := (qi x : ℂ)
noncomputable def d (x : Site) : ℂ := (di x : ℂ)
noncomputable def n (x : Site) : ℂ := (ni x : ℂ)
noncomputable def V (x : Site) : ℂ := (w3 x.1 : ℂ) / 3

lemma q_is_onsite (x : Site) : q x = V x * ψ x := by
  unfold q V ψ qi pi
  push_cast
  ring

lemma raw_zero (x : Site) (hx : x ∉ support35) : rawP x = 0 := by
  simp [rawP, hx]

lemma p_zero (x : Site) (hx : x ∉ support35) : pi x = 0 := by
  simp [pi, raw_zero x hx]

lemma q_zero (x : Site) (hx : x ∉ support35) : qi x = 0 := by
  simp [qi, raw_zero x hx]

lemma n_zero (x : Site) (hx : x ∉ numSites) : ni x = 0 := by
  simp [ni, hx]

-- Computational certificates use ordinary kernel reduction, not native code.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_support_card : support35.card = 35 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma support_nonzero : ∀ x ∈ support35, pi x ≠ 0 := by decide

theorem exact_support (x : Site) : ψ x ≠ 0 ↔ x ∈ support35 := by
  constructor
  · intro h
    by_contra hn
    exact h (by simp [ψ, p_zero x hn])
  · intro h
    change (pi x : ℂ) ≠ 0
    exact_mod_cast (support_nonzero x h)

lemma boundsS : ∀ x ∈ support35,
    -3 ≤ x.1 ∧ x.1 ≤ 3 ∧ -3 ≤ x.2 ∧ x.2 ≤ 3 := by decide
lemma boundsD : ∀ x ∈ offSites,
    -2 ≤ x.1 ∧ x.1 ≤ 2 ∧ -2 ≤ x.2 ∧ x.2 ≤ 2 := by decide
lemma boundsN : ∀ x ∈ numSites,
    -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1 := by decide

def residual (x : Site) : ℤ :=
  d0 * qi x + conv offSites di qi x + conv support35 pi ni x

-- Finite integer certificate: every potentially nonzero coefficient is checked.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma residual_box : ∀ i j : Fin 11,
    residual ((i.val : ℤ)-5, (j.val : ℤ)-5) = 0 := by
  intro i
  fin_cases i <;> decide

/-- The same identity on ALL of Z², including all sites outside the finite box. -/
theorem residual_all (x : Site) : residual x = 0 := by
  by_cases h : -5 ≤ x.1 ∧ x.1 ≤ 5 ∧ -5 ≤ x.2 ∧ x.2 ≤ 5
  · let i : Fin 11 := ⟨(x.1+5).toNat, by omega⟩
    let j : Fin 11 := ⟨(x.2+5).toNat, by omega⟩
    have hi : (i.val : ℤ)-5 = x.1 := by dsimp [i]; omega
    have hj : (j.val : ℤ)-5 = x.2 := by dsimp [j]; omega
    have hx : ((i.val : ℤ)-5, (j.val : ℤ)-5) = x := by rw [hi,hj] <;> rfl
    rw [← hx]
    exact residual_box i j
  · have hq : qi x = 0 := by
      apply q_zero
      intro hx
      have hb := boundsS x hx
      exact h (by omega)
    have hD : conv offSites di qi x = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hz : x-b ∉ support35 := by
        intro hs
        have hb' := boundsD b hb
        have hs' := boundsS (x-b) hs
        simp only [Prod.fst_sub, Prod.snd_sub] at hs'
        exact h (by omega)
      rw [q_zero _ hz, mul_zero]
    have hN : conv support35 pi ni x = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hz : x-b ∉ numSites := by
        intro hs
        have hb' := boundsS b hb
        have hs' := boundsN (x-b) hs
        simp only [Prod.fst_sub, Prod.snd_sub] at hs'
        exact h (by omega)
      rw [n_zero _ hz, mul_zero]
    simp [residual, hq, hD, hN]

lemma cast_conv (B : Finset Site) (f g : Site → ℤ) (x : Site) :
    ((conv B f g x : ℤ) : ℂ) = conv B (fun y => (f y : ℂ)) (fun y => (g y : ℂ)) x := by
  simp [conv, Int.cast_sum, Int.cast_mul]

lemma residual_complex (x : Site) :
    (d0 : ℂ)*q x + conv offSites d q x + conv support35 ψ n x = 0 := by
  have hh := congrArg (fun z : ℤ => (z : ℂ)) (residual_all x)
  simp only [residual, Int.cast_add, Int.cast_mul, Int.cast_zero, cast_conv] at hh
  change (d0 : ℂ) * (qi x : ℂ) +
    conv offSites (fun y => (di y : ℂ)) (fun y => (qi y : ℂ)) x +
    conv support35 (fun y => (pi y : ℂ)) (fun y => (ni y : ℂ)) x = 0
  exact hh

-- These small integer certificates avoid relying on floating-point arithmetic.
lemma off_nonneg : ∀ x ∈ offSites, 0 ≤ di x := by decide
lemma off_sum : (∑ x ∈ offSites, di x) = 800079994 := by decide
lemma d0_value : d0 = 999920006 := rfl
lemma num_bound : ∀ x ∈ numSites, 0 ≤ ni x ∧ ni x ≤ d0 := by decide
lemma q_bound_int : ∀ x ∈ support35, -1000000000000000 ≤ qi x ∧ qi x ≤ 1000000000000000 := by decide

lemma norm_off_sum : (∑ x ∈ offSites, ‖d x‖) = (800079994 : ℝ) := by
  calc
    _ = ∑ x ∈ offSites, (di x : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [d, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast off_nonneg x hx)]
    _ = _ := by exact_mod_cast off_sum

lemma q_bounded : ∃ C : ℝ, ∀ x, ‖q x‖ ≤ C := by
  refine ⟨1000000000000000, ?_⟩
  intro x
  by_cases hx : x ∈ support35
  · have hb := q_bound_int x hx
    rw [q, Complex.norm_intCast, abs_le]
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · simp [q, q_zero x hx]

/-- Construct a genuine bounded kernel on the infinite lattice from the
    Neumann series of the normalized off-diagonal denominator. -/
theorem denominator_solution : ∃ t : Site → ℂ,
    (∃ C : ℝ, ∀ x, ‖t x‖ ≤ C) ∧
    (∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) := by
  let c : Site → ℂ := fun x => -d x/(d0 : ℂ)
  let b : Site → ℂ := fun x => n x/(d0 : ℂ)
  have ha : (d0 : ℝ) > 0 := by norm_num [d0]
  have ha' : (d0 : ℂ) ≠ 0 := by norm_num [d0]
  have hc : (∑ x ∈ offSites, ‖c x‖) ≤ (9/10 : ℝ) := by
    calc
      _ = (∑ x ∈ offSites, ‖d x‖) / (d0 : ℝ) := by
        simp only [c, norm_div, norm_neg, Complex.norm_intCast, abs_of_pos ha, Finset.sum_div]
      _ ≤ _ := by rw [norm_off_sum]; norm_num [d0]
  have hb (x : Site) : ‖b x‖ ≤ 1 := by
    by_cases hx : x ∈ numSites
    · obtain ⟨h0,h1⟩ := num_bound x hx
      have h0' : (0 : ℝ) ≤ (ni x : ℝ) := by exact_mod_cast h0
      have h1' : (ni x : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast h1
      simp only [b, n, norm_div, Complex.norm_intCast, abs_of_nonneg h0', abs_of_pos ha]
      exact (div_le_iff₀ ha).2 (by simpa using h1')
    · simp [b, n, n_zero x hx]
  obtain ⟨t, ht, hfix⟩ := neumann_kernel offSites c b (9/10) 1
    (by norm_num) (by norm_num) (by norm_num) hc hb
  refine ⟨t, ⟨_,ht⟩, ?_⟩
  intro x
  have he : conv offSites c t x = -(conv offSites d t x)/(d0 : ℂ) := by
    unfold conv
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y hy
    dsimp [c]
    ring
  calc
    (d0 : ℂ)*t x + conv offSites d t x =
        (d0 : ℂ)*(b x + conv offSites c t x) + conv offSites d t x := by rw [← hfix x]
    _ = n x := by
      rw [he]
      dsimp [b]
      field_simp [ha'] <;> ring

/-- Existence of a bounded, nonzero hopping kernel and a full-space,
    exactly 35-site eigenstate. This is a pointwise statement, not a spectral
    theorem about the unique isolated flat band. -/
theorem full_space_eigenstate : ∃ t : Site → ℂ,
    (∃ C : ℝ, ∀ x, ‖t x‖ ≤ C) ∧
    (∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) ∧
    CLSAudit.EigenOnSupport support35 t V ψ 0 ∧
    (∀ x, ψ x ≠ 0 ↔ x ∈ support35) ∧ support35.card = 35 := by
  obtain ⟨t, ht, hker⟩ := denominator_solution
  have hdom : (∑ x ∈ offSites, ‖d x‖) < (d0 : ℝ) := by
    rw [norm_off_sum]; norm_num [d0]
  have hker' : ∀ x, ((d0 : ℝ) : ℂ)*t x + conv offSites d t x = n x := by
    intro x
    simpa using hker x
  have hcert : ∀ x, ((d0 : ℝ) : ℂ)*q x + conv offSites d q x + conv support35 ψ n x = 0 := by
    intro x
    simpa using residual_complex x
  have h := rational_kernel_transfer offSites support35 d ψ q n t (d0 : ℝ)
    hdom ht q_bounded hker' hcert
  refine ⟨t, ht, hker, ?_, exact_support, exact_support_card⟩
  intro y
  have hh := h y
  rw [q_is_onsite] at hh
  change (∑ r ∈ support35, t (y-r)*ψ r) = (0-V y)*ψ y
  simp only [conv, zero_sub] at hh ⊢
  have hsum : (∑ r ∈ support35, t (y-r)*ψ r) =
      ∑ r ∈ support35, ψ r*t (y-r) := by
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hsum]
  linear_combination hh

#print axioms CLS35.exact_support_card
#print axioms CLS35.exact_support
#print axioms CLS35.residual_all
#print axioms CLS35.denominator_solution
#print axioms CLS35.full_space_eigenstate
end CLS35

namespace CLS35
open CLSKernel

lemma off_even : ∀ x ∈ offSites, x.1 % 2 = 0 := by decide
lemma num_odd : ∀ x ∈ numSites, x.1 % 2 = 1 := by decide
lemma numerator_nonzero : n (1,0) ≠ 0 := by
  have h : ni (1,0) ≠ 0 := by decide
  change (ni (1,0) : ℂ) ≠ 0
  exact_mod_cast h

/-- Every bounded solution of the denominator equation is odd-hopping. -/
theorem denominator_parity (t : Site → ℂ)
    (ht : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C)
    (hker : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) :
    ∀ x, x.1 % 2 = 0 → t x = 0 := by
  let f : Site → ℂ := fun x => if x.1 % 2 = 0 then t x else 0
  have hdom : (∑ b ∈ offSites, ‖d b‖) < (d0 : ℝ) := by
    rw [norm_off_sum]; norm_num [d0]
  have hbd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := ht
    refine ⟨C, ?_⟩
    intro x
    have hc : 0 ≤ C := le_trans (norm_nonneg _) (hC x)
    by_cases hx : x.1 % 2 = 0
    · simp only [f, if_pos hx]
      exact hC x
    · simp only [f, if_neg hx, norm_zero]
      exact hc
  have hzero (x : Site) : ((d0 : ℝ) : ℂ)*f x + conv offSites d f x = 0 := by
    have hc : conv offSites d f x = if x.1 % 2 = 0 then conv offSites d t x else 0 := by
      by_cases hx : x.1 % 2 = 0
      · rw [if_pos hx]
        apply Finset.sum_congr rfl
        intro b hb
        have h := off_even b hb
        have h' : (x-b).1 % 2 = 0 := by simp only [Prod.fst_sub]; omega
        simp only [f, if_pos h']
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro b hb
        have h := off_even b hb
        have h' : (x-b).1 % 2 ≠ 0 := by simp only [Prod.fst_sub]; omega
        simp only [f, if_neg h', mul_zero]
    rw [hc]
    by_cases hx : x.1 % 2 = 0
    · have hn : n x = 0 := by
        have hn' : x ∉ numSites := by intro hm; have h := num_odd x hm; omega
        simp [n,n_zero x hn']
      simp only [f, if_pos hx]
      simpa [hn] using hker x
    · simp only [f, if_neg hx, mul_zero, add_zero]
  have hz := dominant_injective offSites d f (d0 : ℝ) hdom hbd hzero
  intro x hx
  have hh := congrFun hz x
  change (if x.1 % 2 = 0 then t x else 0) = 0 at hh
  rw [if_pos hx] at hh
  exact hh

/-- The denominator equation forces a nonzero hopping kernel. -/
theorem denominator_nonzero (t : Site → ℂ)
    (hker : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) : t ≠ 0 := by
  intro h
  have hh := hker (1,0)
  rw [h] at hh
  have hz : n (1,0) = 0 := by simpa [conv] using hh.symm
  exact numerator_nonzero hz

/-- Pointwise decay from the finite difference equation.  The bound holds
    outside square shells and is a geometric estimate, not a truncation. -/
theorem denominator_decay (t : Site → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ht : ∀ x, ‖t x‖ ≤ C)
    (hker : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) :
    ∀ m : ℕ, ∀ x : Site,
      (x.1 < -(2*(m:ℤ)+1) ∨ 2*(m:ℤ)+1 < x.1 ∨
       x.2 < -(2*(m:ℤ)+1) ∨ 2*(m:ℤ)+1 < x.2) →
      ‖t x‖ ≤ C*(9/10 : ℝ)^m := by
  intro m
  induction m with
  | zero => intro x hx; simpa using ht x
  | succ m ih =>
    intro x hx
    have hnum : x ∉ numSites := by
      intro h
      have hh := boundsN x h
      omega
    have hn : n x = 0 := by simp [n,n_zero x hnum]
    have he := hker x
    rw [hn] at he
    have he' : (d0 : ℂ)*t x = -conv offSites d t x := eq_neg_of_add_eq_zero_left he
    have hnorm := congrArg norm he'
    have hpos : (d0 : ℝ) > 0 := by norm_num [d0]
    rw [norm_mul, norm_neg, Complex.norm_intCast, abs_of_pos hpos] at hnorm
    have hsum : ‖conv offSites d t x‖ ≤
        (∑ b ∈ offSites, ‖d b‖)*(C*(9/10 : ℝ)^m) := by
      calc
        _ ≤ ∑ b ∈ offSites, ‖d b‖*(C*(9/10 : ℝ)^m) := by
          apply norm_sum_le_of_le
          intro b hb
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply ih
          have hh := boundsD b hb
          simp only [Prod.fst_sub, Prod.snd_sub]
          omega
        _ = _ := by rw [Finset.sum_mul]
    have hratio : (∑ b ∈ offSites, ‖d b‖) ≤ (d0 : ℝ)*(9/10) := by
      rw [norm_off_sum]; norm_num [d0]
    have hmul := mul_le_mul_of_nonneg_right hratio
      (mul_nonneg hC (pow_nonneg (by norm_num : (0:ℝ) ≤ 9/10) m))
    have hh : (d0 : ℝ)*‖t x‖ ≤ (d0 : ℝ)*(C*(9/10 : ℝ)^(m+1)) := by
      rw [hnorm, pow_succ]
      calc
        _ ≤ _ := hsum
        _ ≤ (d0 : ℝ)*(9/10)*(C*(9/10 : ℝ)^m) := hmul
        _ = _ := by ring
    by_contra! hlt
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hlt hpos)

#print axioms CLS35.denominator_parity
#print axioms CLS35.denominator_nonzero
#print axioms CLS35.denominator_decay
end CLS35

namespace CLS35
open CLSKernel

/-- The bounded solution is unique, so the symmetry of the finite denominator
    equation fixes the symmetry of the hopping kernel itself. -/
theorem denominator_unique (t u : Site → ℂ)
    (ht : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C) (hu : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C)
    (hkt : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x)
    (hku : ∀ x, (d0 : ℂ)*u x + conv offSites d u x = n x) : t = u := by
  let f : Site → ℂ := fun x => t x-u x
  have hdom : (∑ b ∈ offSites, ‖d b‖) < (d0 : ℝ) := by
    rw [norm_off_sum]; norm_num [d0]
  have hbd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := ht
    obtain ⟨D,hD⟩ := hu
    exact ⟨C+D, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩
  have hzero (x : Site) : ((d0 : ℝ) : ℂ)*f x + conv offSites d f x = 0 := by
    have hconv : conv offSites d f x = conv offSites d t x - conv offSites d u x := by
      simp [conv, f, mul_sub, Finset.sum_sub_distrib]
    rw [hconv]
    dsimp [f]
    push_cast
    linear_combination hkt x - hku x
  have hz := dominant_injective offSites d f (d0 : ℝ) hdom hbd hzero
  funext x
  exact sub_eq_zero.mp (congrFun hz x)

lemma off_symmetric : ∀ b ∈ offSites, -b ∈ offSites ∧ di (-b) = di b := by decide
lemma num_symmetric : ∀ b ∈ numSites, -b ∈ numSites ∧ ni (-b) = ni b := by decide

lemma numerator_even (x : Site) : n (-x) = n x := by
  by_cases hx : x ∈ numSites
  · change (ni (-x) : ℂ) = (ni x : ℂ)
    exact_mod_cast (num_symmetric x hx).2
  · have hnx : -x ∉ numSites := by
      intro h
      have hh := (num_symmetric (-x) h).1
      exact hx (by simpa using hh)
    simp [n, n_zero _ hx, n_zero _ hnx]

/-- The hopping coefficients are real and inversion symmetric (hence Hermitian). -/
theorem denominator_hermitian (t : Site → ℂ)
    (ht : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C)
    (hker : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) :
    (∀ x, star (t x) = t x) ∧ (∀ x, t (-x) = t x) := by
  have hconj := denominator_unique t (fun x => star (t x)) ht
    (by obtain ⟨C,hC⟩ := ht; exact ⟨C,fun x => by simpa using hC x⟩) hker
    (by intro x
        have hh := congrArg star (hker x)
        simpa [conv, d, n, star_add, star_mul, star_sum, mul_comm] using hh)
  have href := denominator_unique t (fun x => t (-x)) ht
    (by obtain ⟨C,hC⟩ := ht; exact ⟨C,fun x => hC (-x)⟩) hker
    (by intro x
        have hconv : conv offSites d (fun y => t (-y)) x = conv offSites d t (-x) := by
          unfold conv
          refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
          · intro b hb; exact (off_symmetric b hb).1
          · intro b hb c hc he; exact neg_injective he
          · intro b hb; exact ⟨-b, (off_symmetric b hb).1, neg_neg b⟩
          · intro b hb
            have hd : d (-b) = d b := by
              change (di (-b) : ℂ) = (di b : ℂ)
              exact_mod_cast (off_symmetric b hb).2
            rw [hd]
            have he : -(x-b) = -x-(-b) := by abel
            change d b * t (-(x-b)) = d b * t (-x-(-b))
            rw [he]
        rw [hconv, ← numerator_even x]
        exact hker (-x))
  exact ⟨fun x => (congrFun hconj x).symm, fun x => (congrFun href x).symm⟩

/-- Full pointwise eigenstate with bounded, nonzero, real, inversion-symmetric,
    odd-displacement hopping. No uniqueness or spectral-gap assertion is made. -/
theorem physical_pointwise_counterexample : ∃ t : Site → ℂ,
    t ≠ 0 ∧ (∃ C : ℝ, ∀ x, ‖t x‖ ≤ C) ∧
    (∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) ∧
    (∀ x, x.1 % 2 = 0 → t x = 0) ∧
    (∀ x, star (t x) = t (-x)) ∧
    CLSAudit.EigenOnSupport support35 t V ψ 0 ∧
    (∀ x, ψ x ≠ 0 ↔ x ∈ support35) ∧ support35.card = 35 := by
  obtain ⟨t, hbd, hker, he, hs, hcard⟩ := full_space_eigenstate
  have hh := denominator_hermitian t hbd hker
  exact ⟨t, denominator_nonzero t hker, hbd, hker, denominator_parity t hbd hker,
    fun x => (hh.1 x).trans (hh.2 x).symm, he, hs, hcard⟩

#print axioms CLS35.denominator_unique
#print axioms CLS35.denominator_hermitian
#print axioms CLS35.physical_pointwise_counterexample
end CLS35


/- Infinite-support argument for the constructed hopping kernel. -/
namespace CLS35
open CLSKernel

lemma corner_nonzero : d (2,2) ≠ 0 := by
  change (di (2,2) : ℂ) ≠ 0
  have h : di (2,2) = 1 := by decide
  rw [h]
  norm_num

/-- No bounded solution of the denominator equation can have finite support.
    This proves genuine infinite range without Fourier analysis. -/
theorem denominator_infinite_support (t : Site → ℂ)
    (ht : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C)
    (hker : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) :
    ¬ (∃ B : Finset Site, ∀ x, t x ≠ 0 → x ∈ B) := by
  classical
  rintro ⟨B, hB⟩
  have hnon := denominator_nonzero t hker
  have hex : ∃ x, t x ≠ 0 := by
    by_contra h
    apply hnon
    funext x
    by_contra hx
    exact h ⟨x,hx⟩
  obtain ⟨w, hw⟩ := hex
  have href := (denominator_hermitian t ht hker).2
  have hpos : ∃ w : Site, 0 ≤ w.1 ∧ t w ≠ 0 := by
    by_cases h : 0 ≤ w.1
    · exact ⟨w,h,hw⟩
    · refine ⟨-w, ?_, ?_⟩
      · change 0 ≤ -w.1
        omega
      · rw [href w]
        exact hw
  obtain ⟨w, hwpos, hwt⟩ := hpos
  let S := B.filter (fun x => t x ≠ 0)
  have memS (x : Site) : x ∈ S ↔ t x ≠ 0 := by
    simp only [S, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB x h,h⟩⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S Prod.fst ⟨w,(memS w).2 hwt⟩
  let U := S.filter (fun x => x.1 = u.1)
  have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨x, hx, hsecond⟩ := Finset.exists_max_image U Prod.snd ⟨u,huU⟩
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have hxfirst : x.1 = u.1 := (Finset.mem_filter.mp hx).2
  have hxpos : 0 ≤ x.1 := by
    have hh := hmax w ((memS w).2 hwt)
    omega
  have zero_out (v : Site) (hv : x.1 < v.1 ∨ (v.1 = x.1 ∧ x.2 < v.2)) : t v = 0 := by
    by_contra hn
    have hvS := (memS v).2 hn
    rcases hv with hh | ⟨hh,hk⟩
    · have hm := hmax v hvS
      omega
    · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvS,hh.trans hxfirst⟩
      have hm := hsecond v hvU
      omega
  let y : Site := x + (2,2)
  have hy : t y = 0 := by
    apply zero_out
    left
    change x.1 < x.1 + 2
    omega
  have hyn : n y = 0 := by
    have hnot : y ∉ numSites := by
      intro hm
      have h := (boundsN y hm).2.1
      change x.1 + 2 ≤ 1 at h
      omega
    simp [n,n_zero y hnot]
  have hc : (2,2) ∈ offSites := by decide
  have hsum : conv offSites d t y = d (2,2) * t (y-(2,2)) := by
    unfold conv
    apply Finset.sum_eq_single_of_mem (2,2) hc
    intro b hb hne
    have hd := boundsD b hb
    have hz : t (y-b) = 0 := by
      apply zero_out
      change x.1 < x.1+2-b.1 ∨ (x.1+2-b.1=x.1 ∧ x.2 < x.2+2-b.2)
      by_cases h : b.1 = 2
      · right
        have h2 : b.2 ≠ 2 := by
          intro hh
          apply hne
          exact Prod.ext h hh
        constructor <;> omega
      · left
        omega
    rw [hz,mul_zero]
  have hh := hker y
  rw [hy,hyn,mul_zero,zero_add,hsum] at hh
  have he : y-(2,2) = x := by simp [y]
  rw [he] at hh
  exact (mul_ne_zero corner_nonzero ((memS x).1 hxS)) hh

#print axioms CLS35.denominator_infinite_support
end CLS35

namespace CLSKernel

/-- Translating a finite summation set preserves any uniform mass bound. -/
lemma translated_mass {G : Type*} [AddCommGroup G] (U : Finset G)
    (f : G → ℂ) (L : ℝ) (a : G)
    (hf : ∀ U : Finset G, ∑ x ∈ U, ‖f x‖ ≤ L) :
    ∑ x ∈ U, ‖f (x-a)‖ ≤ L := by
  classical
  let T := U.image (fun x => x-a)
  have he : (∑ x ∈ U, ‖f (x-a)‖) = ∑ x ∈ T, ‖f x‖ := by
    dsimp [T]
    rw [Finset.sum_image]
    intro x hx y hy h
    exact sub_left_inj.mp h
  rw [he]
  exact hf T

/-- A finite convolution preserves a uniform bound on finite norm sums. -/
lemma conv_mass {G : Type*} [AddCommGroup G] (B U : Finset G)
    (c f : G → ℂ) (L : ℝ)
    (hf : ∀ U : Finset G, ∑ x ∈ U, ‖f x‖ ≤ L) :
    ∑ x ∈ U, ‖conv B c f x‖ ≤ (∑ a ∈ B, ‖c a‖)*L := by
  calc
    _ ≤ ∑ x ∈ U, ∑ a ∈ B, ‖c a‖*‖f (x-a)‖ := by
      apply Finset.sum_le_sum
      intro x hx
      unfold conv
      apply norm_sum_le_of_le
      intro a ha
      rw [norm_mul]
    _ = ∑ a ∈ B, ∑ x ∈ U, ‖c a‖*‖f (x-a)‖ := Finset.sum_comm
    _ ≤ ∑ a ∈ B, ‖c a‖*L := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (translated_mass U f L a hf) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- A Neumann kernel with summable source is absolutely summable, proved
    by bounding finite norm sums before taking the infinite sum. -/
theorem neumann_kernel_l1 {G : Type*} [AddCommGroup G]
    (B : Finset G) (c b : G → ℂ) (r M L : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hc : (∑ j ∈ B, ‖c j‖) ≤ r) (hb : ∀ x, ‖b x‖ ≤ M)
    (hbL : ∀ U : Finset G, ∑ x ∈ U, ‖b x‖ ≤ L) :
    ∃ t : G → ℂ, (∀ x, ‖t x‖ ≤ ∑' j : ℕ, M*r^j) ∧
      (Summable (fun x => ‖t x‖)) ∧
      (∀ x, t x = b x + conv B c t x) := by
  let f := iterateKernel B c b
  have hbound (j : ℕ) (x : G) : ‖f j x‖ ≤ M*r^j := by
    induction j generalizing x with
    | zero => simpa [f, iterateKernel] using hb x
    | succ j ih =>
      change ‖conv B c (f j) x‖ ≤ M*r^(j+1)
      calc
        _ ≤ (∑ a ∈ B, ‖c a‖) * (M*r^j) := conv_bound B c (f j) _ ih x
        _ ≤ r*(M*r^j) := mul_le_mul_of_nonneg_right hc (mul_nonneg hM (pow_nonneg hr0 _))
        _ = _ := by rw [pow_succ]; ring
  have hmass (j : ℕ) (U : Finset G) : ∑ x ∈ U, ‖f j x‖ ≤ L*r^j := by
    induction j generalizing U with
    | zero => simpa [f, iterateKernel] using hbL U
    | succ j ih =>
      change (∑ x ∈ U, ‖conv B c (f j) x‖) ≤ L*r^(j+1)
      calc
        _ ≤ (∑ a ∈ B, ‖c a‖)*(L*r^j) := conv_mass B U c (f j) _ ih
        _ ≤ r*(L*r^j) := mul_le_mul_of_nonneg_right hc (mul_nonneg hL (pow_nonneg hr0 _))
        _ = _ := by rw [pow_succ]; ring
  have hs : Summable (fun j : ℕ => M*r^j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left M
  have hsL : Summable (fun j : ℕ => L*r^j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left L
  have hf (x : G) : Summable (fun j => f j x) := hs.of_norm_bounded (fun j => hbound j x)
  have hnorm (x : G) : Summable (fun j => ‖f j x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound j x) hs
  let t : G → ℂ := fun x => ∑' j, f j x
  refine ⟨t, fun x => tsum_of_norm_bounded hs.hasSum (fun j => hbound j x), ?_, ?_⟩
  · apply summable_of_sum_le (c := ∑' j : ℕ, L*r^j) (fun x => norm_nonneg (t x))
    intro U
    calc
      _ ≤ ∑ x ∈ U, ∑' j : ℕ, ‖f j x‖ := by
        apply Finset.sum_le_sum
        intro x hx
        exact tsum_of_norm_bounded (hnorm x).hasSum (fun j => le_rfl)
      _ = ∑' j : ℕ, ∑ x ∈ U, ‖f j x‖ := by
        rw [Summable.tsum_finsetSum (fun x hx => hnorm x)]
      _ ≤ ∑' j : ℕ, L*r^j := by
        exact (Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg (fun x hx => norm_nonneg _))
          (fun j => hmass j U) hsL).tsum_mono hsL (fun j => hmass j U)
  · intro x
    have hswap : (∑' j : ℕ, conv B c (f j) x) = conv B c t x := by
      unfold conv
      rw [Summable.tsum_finsetSum (fun a ha => (hf (x-a)).mul_left (c a))]
      apply Finset.sum_congr rfl
      intro a ha
      rw [tsum_mul_left]
    change (∑' j, f j x) = b x + conv B c t x
    rw [(hf x).tsum_eq_zero_add]
    change b x + (∑' j : ℕ, conv B c (f j) x) = _
    rw [hswap]

#print axioms CLSKernel.neumann_kernel_l1
end CLSKernel

namespace CLS35
open CLSKernel

/-- An absolutely summable solution of the actual denominator equation. -/
theorem denominator_l1_solution : ∃ t : Site → ℂ,
    (∃ C : ℝ, ∀ x, ‖t x‖ ≤ C) ∧ Summable (fun x => ‖t x‖) ∧
    (∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) := by
  classical
  let c : Site → ℂ := fun x => -d x/(d0 : ℂ)
  let b : Site → ℂ := fun x => n x/(d0 : ℂ)
  have ha : (d0 : ℝ) > 0 := by norm_num [d0]
  have ha' : (d0 : ℂ) ≠ 0 := by norm_num [d0]
  have hc : (∑ x ∈ offSites, ‖c x‖) ≤ (9/10 : ℝ) := by
    calc
      _ = (∑ x ∈ offSites, ‖d x‖) / (d0 : ℝ) := by
        simp only [c, norm_div, norm_neg, Complex.norm_intCast, abs_of_pos ha, Finset.sum_div]
      _ ≤ _ := by rw [norm_off_sum]; norm_num [d0]
  have hb (x : Site) : ‖b x‖ ≤ 1 := by
    by_cases hx : x ∈ numSites
    · obtain ⟨h0,h1⟩ := num_bound x hx
      have h0' : (0 : ℝ) ≤ (ni x : ℝ) := by exact_mod_cast h0
      have h1' : (ni x : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast h1
      simp only [b, n, norm_div, Complex.norm_intCast, abs_of_nonneg h0', abs_of_pos ha]
      exact (div_le_iff₀ ha).2 (by simpa using h1')
    · simp [b, n, n_zero x hx]
  have hbL (U : Finset Site) : ∑ x ∈ U, ‖b x‖ ≤ (numSites.card : ℝ) := by
    let A := U ∩ numSites
    have hA : A ⊆ U := Finset.inter_subset_left
    have hA' : A ⊆ numSites := Finset.inter_subset_right
    have he : (∑ x ∈ A, ‖b x‖) = ∑ x ∈ U, ‖b x‖ := by
      apply Finset.sum_subset hA
      intro x hx hn
      have hnot : x ∉ numSites := by
        intro hm
        exact hn (Finset.mem_inter.mpr ⟨hx,hm⟩)
      simp [b,n,n_zero x hnot]
    rw [← he]
    calc
      _ ≤ ∑ x ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun x hx => hb x)
      _ = (A.card : ℝ) := by simp
      _ ≤ (numSites.card : ℝ) := by exact_mod_cast Finset.card_le_card hA'
  obtain ⟨t, ht, hsum, hfix⟩ := neumann_kernel_l1 offSites c b (9/10) 1
    (numSites.card : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) hc hb hbL
  refine ⟨t, ⟨_,ht⟩, hsum, ?_⟩
  intro x
  have he : conv offSites c t x = -(conv offSites d t x)/(d0 : ℂ) := by
    unfold conv
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y hy
    dsimp [c]
    ring
  calc
    (d0 : ℂ)*t x + conv offSites d t x =
        (d0 : ℂ)*(b x + conv offSites c t x) + conv offSites d t x := by rw [← hfix x]
    _ = n x := by
      rw [he]
      dsimp [b]
      field_simp [ha'] <;> ring

/-- Every bounded denominator solution is absolutely summable, by uniqueness. -/
theorem denominator_summable (t : Site → ℂ)
    (ht : ∃ C : ℝ, ∀ x, ‖t x‖ ≤ C)
    (hker : ∀ x, (d0 : ℂ)*t x + conv offSites d t x = n x) :
    Summable (fun x => ‖t x‖) := by
  obtain ⟨u, hu, hs, hk⟩ := denominator_l1_solution
  rw [denominator_unique t u ht hu hker hk]
  exact hs

/-- Strengthens the pointwise witness with genuine infinite range and l1 hopping.
    Does not assert connectivity or the uniqueness/gap of Bloch eigenvalues. -/
theorem absolutely_summable_infinite_range_counterexample : ∃ t : Site → ℂ,
    Summable (fun x => ‖t x‖) ∧
    (¬ ∃ B : Finset Site, ∀ x, t x ≠ 0 → x ∈ B) ∧
    t ≠ 0 ∧ (∀ x, x.1 % 2 = 0 → t x = 0) ∧
    (∀ x, star (t x) = t (-x)) ∧
    CLSAudit.EigenOnSupport support35 t V ψ 0 ∧
    (∀ x, ψ x ≠ 0 ↔ x ∈ support35) ∧ support35.card = 35 := by
  obtain ⟨t, hn, hb, hk, hp, hh, he, hs, hcard⟩ := physical_pointwise_counterexample
  exact ⟨t, denominator_summable t hb hk, denominator_infinite_support t hb hk,
    hn, hp, hh, he, hs, hcard⟩

#print axioms CLS35.denominator_l1_solution
#print axioms CLS35.denominator_summable
#print axioms CLS35.absolutely_summable_infinite_range_counterexample
end CLS35

/- Fourier-symbol tools and the infinite-range unique-resonance obstruction. -/
namespace CLSFourier
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
open UnitAddTorus MeasureTheory Filter Topology
open scoped BigOperators

abbrev Lat (d : ℕ) := Fin d → ℤ
abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)

noncomputable def symbol {d : ℕ} (f : Lat d → ℂ) : ContinuousMap (Tor d) ℂ :=
  ∑' a : Lat d, f a • mFourier a

lemma symbol_summable {d : ℕ} (f : Lat d → ℂ)
    (hf : Summable (fun a => ‖f a‖)) :
    Summable (fun a => f a • mFourier a) := by
  apply hf.of_norm_bounded
  intro a
  rw [norm_smul, mFourier_norm, mul_one]

lemma symbol_apply {d : ℕ} (f : Lat d → ℂ)
    (hf : Summable (fun a => ‖f a‖)) (k : Tor d) :
    symbol f k = ∑' a, f a * mFourier a k := by
  have hh := (ContinuousMap.evalCLM ℂ k).hasSum (symbol_summable f hf).hasSum
  have h := hh.tsum_eq
  simpa [symbol, smul_eq_mul, Function.comp_def] using h.symm


local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private noncomputable def haar1 : Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle

private noncomputable def haarD (d : ℕ) : Measure (Tor d) :=
  Measure.pi (fun _ : Fin d => haar1)

local instance : IsProbabilityMeasure haar1 := by
  unfold haar1
  infer_instance

local instance (d : ℕ) : IsProbabilityMeasure (haarD d) := by
  unfold haarD
  infer_instance

private lemma circle_mode_integral (n : ℤ) :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier n x ∂haar1) =
      if n = 0 then 1 else 0 := by
  have hh := congrFun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  change (∫ x : AddCircle (1 : ℝ),
    AddCircle.fourier (-(0 : ℤ)) x • AddCircle.fourier n x ∂haar1) = _ at hh
  simpa only [neg_zero, AddCircle.fourier_zero, one_smul, Pi.single_apply, eq_comm] using hh

private lemma mode_integral {d : ℕ} (b : Lat d) :
    (∫ k : Tor d, mFourier b k ∂haarD d) = if b = 0 then 1 else 0 := by
  classical
  change (∫ k : Tor d, (∏ i : Fin d, AddCircle.fourier (b i) (k i)) ∂haarD d) = _
  unfold haarD
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [circle_mode_integral]
  by_cases hb : b = 0
  · subst b
    simp
  · rw [if_neg hb]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h
      apply hb
      funext i
      by_contra h'
      exact h ⟨i, h'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma mode_norm {d : ℕ} (b : Lat d) (k : Tor d) :
    ‖mFourier b k‖ = 1 := by
  simp only [mFourier, AddCircle.fourier_apply, ContinuousMap.coe_mk,
    norm_prod, Circle.norm_coe, Finset.prod_const_one]

#print axioms circle_mode_integral
#print axioms mode_integral

/-- Extract a Fourier coefficient by integrating the shifted series. -/
theorem symbol_injective_zero {d : ℕ} (f : Lat d → ℂ)
    (hf : Summable (fun a => ‖f a‖)) (hz : symbol f = 0) : f = 0 := by
  classical
  funext a
  change f a = 0
  let F : Lat d → Tor d → ℂ := fun b k => f b * mFourier (b - a) k
  have hnorm (b : Lat d) (k : Tor d) : ‖F b k‖ = ‖f b‖ := by
    simp only [F, norm_mul, mode_norm, mul_one]
  have hInt (b : Lat d) : Integrable (F b) (haarD d) := by
    have hc : Continuous (F b) := (mFourier (b - a)).continuous.const_mul (f b)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNormInt (b : Lat d) : (∫ k : Tor d, ‖F b k‖ ∂haarD d) = ‖f b‖ := by
    simp only [hnorm, integral_const, probReal_univ, one_smul]
  have hsum : Summable (fun b => ∫ k : Tor d, ‖F b k‖ ∂haarD d) := by
    simpa only [hNormInt] using hf
  have hpoint (k : Tor d) : (∑' b : Lat d, F b k) = 0 := by
    calc
      _ = ∑' b : Lat d, (f b * mFourier b k) * mFourier (-a) k := by
        apply tsum_congr
        intro b
        simp only [F, sub_eq_add_neg, mFourier_add, mul_assoc]
      _ = symbol f k * mFourier (-a) k := by
        rw [tsum_mul_right, symbol_apply f hf]
      _ = 0 := by rw [hz]; simp
  have htotal : (∑' b : Lat d, ∫ k : Tor d, F b k ∂haarD d) = 0 := by
    calc
      _ = ∫ k : Tor d, (∑' b : Lat d, F b k) ∂haarD d :=
        integral_tsum_of_summable_integral_norm hInt hsum
      _ = 0 := by simp only [hpoint, integral_zero]
  have hcoef (b : Lat d) : (∫ k : Tor d, F b k ∂haarD d) =
      f b * (if b - a = 0 then 1 else 0) := by
    change (∫ k : Tor d, f b * mFourier (b-a) k ∂haarD d) = _
    rw [integral_const_mul, mode_integral]
  have hsingle : (∑' b : Lat d, ∫ k : Tor d, F b k ∂haarD d) = f a := by
    rw [tsum_eq_single a]
    · simp [hcoef]
    · intro b hb
      simp [hcoef, sub_ne_zero.mpr hb]
  exact hsingle.symm.trans htotal

#print axioms CLSFourier.symbol_injective_zero
end CLSFourier

namespace CLSFourier
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
open UnitAddTorus MeasureTheory Filter Topology
open scoped BigOperators

/-- The finite wavefunction has exactly its finite Fourier expansion. -/
lemma finite_symbol_apply {d : ℕ} (S : Finset (Lat d)) (p : Lat d → ℂ)
    (hout : ∀ x, x ∉ S → p x = 0) (k : Tor d) :
    symbol p k = ∑ a ∈ S, p a * mFourier a k := by
  have hs : Summable (fun a => ‖p a‖) := by
    apply summable_of_ne_finset_zero (s := S)
    intro a ha
    simp [hout a ha]
  rw [symbol_apply p hs, tsum_eq_sum (s := S)]
  intro a ha
  simp [hout a ha]

/-- Pullback of the unit torus to the real covering space. -/
def liftTorus {d : ℕ} (x : Fin d → ℝ) : Tor d := fun i => (x i : AddCircle (1 : ℝ))

lemma lift_surjective {d : ℕ} : Function.Surjective (liftTorus (d := d)) := by
  classical
  intro k
  have h (i : Fin d) : ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = k i :=
    QuotientAddGroup.mk_surjective (k i)
  choose r hr using h
  exact ⟨r, funext hr⟩

lemma lift_continuous {d : ℕ} : Continuous (liftTorus (d := d)) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

/-- The real phase of the multivariate Fourier monomial. -/
noncomputable def phase {d : ℕ} (a : Lat d) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, 2 * Real.pi * (a i : ℝ) * x i

lemma mFourier_lift_phase {d : ℕ} (a : Lat d) (x : Fin d → ℝ) :
    mFourier a (liftTorus x) = Complex.exp ((phase a x : ℂ) * Complex.I) := by
  classical
  change (∏ i : Fin d, AddCircle.fourier (a i) (liftTorus x i)) = _
  calc
    _ = ∏ i : Fin d, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a i : ℂ) * (x i : ℂ) / 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact AddCircle.fourier_coe_apply
    _ = Complex.exp (∑ i : Fin d, 2 * (Real.pi : ℂ) * Complex.I * (a i : ℂ) * (x i : ℂ) / 1) :=
      (Complex.exp_sum Finset.univ _).symm
    _ = _ := by
      congr 1
      rw [phase, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      push_cast
      ring

private lemma phase_analytic {d : ℕ} (a : Lat d) (x : Fin d → ℝ) :
    AnalyticAt ℝ (phase a) x := by
  classical
  have hterm (i : Fin d) : AnalyticAt ℝ (fun y : Fin d → ℝ =>
      2 * Real.pi * (a i : ℝ) * y i) x := by
    have hproj : AnalyticAt ℝ (fun y : Fin d → ℝ => y i) x := by
      exact (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).analyticAt x
    exact (analyticAt_const (v := 2 * Real.pi * (a i : ℝ))).fun_mul hproj
  have hsum (U : Finset (Fin d)) : AnalyticAt ℝ
      (fun y : Fin d → ℝ => ∑ i ∈ U, 2 * Real.pi * (a i : ℝ) * y i) x := by
    induction U using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := x))
    | @insert i U hi ih =>
      simpa only [Finset.sum_insert hi] using (hterm i).fun_add ih
  exact hsum Finset.univ

/-- Both real components are real analytic.  This avoids the competing
    real normed-space instances on the complex codomain. -/
lemma finite_symbol_analytic {d : ℕ} (S : Finset (Lat d)) (p : Lat d → ℂ)
    (hout : ∀ x, x ∉ S → p x = 0) :
    AnalyticOnNhd ℝ (fun x : Fin d → ℝ => (symbol p (liftTorus x)).re) Set.univ ∧
    AnalyticOnNhd ℝ (fun x : Fin d → ℝ => (symbol p (liftTorus x)).im) Set.univ := by
  classical
  have hre (y : Fin d → ℝ) : (symbol p (liftTorus y)).re =
      ∑ a ∈ S, ((p a).re * Real.cos (phase a y) - (p a).im * Real.sin (phase a y)) := by
    rw [finite_symbol_apply S p hout]
    simp only [Complex.re_sum, Complex.mul_re, mFourier_lift_phase,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him (y : Fin d → ℝ) : (symbol p (liftTorus y)).im =
      ∑ a ∈ S, ((p a).re * Real.sin (phase a y) + (p a).im * Real.cos (phase a y)) := by
    rw [finite_symbol_apply S p hout]
    simp only [Complex.im_sum, Complex.mul_im, mFourier_lift_phase,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hs (x : Fin d → ℝ) (a : Lat d) : AnalyticAt ℝ (fun y => Real.sin (phase a y)) x := by
    exact (Real.analyticAt_sin (x := phase a x)).comp (phase_analytic a x)
  have hc (x : Fin d → ℝ) (a : Lat d) : AnalyticAt ℝ (fun y => Real.cos (phase a y)) x := by
    exact (Real.analyticAt_cos (x := phase a x)).comp (phase_analytic a x)
  have hR : (fun y : Fin d → ℝ => (symbol p (liftTorus y)).re) =
      (fun y => ∑ a ∈ S, ((p a).re * Real.cos (phase a y) - (p a).im * Real.sin (phase a y))) := funext hre
  have hI : (fun y : Fin d → ℝ => (symbol p (liftTorus y)).im) =
      (fun y => ∑ a ∈ S, ((p a).re * Real.sin (phase a y) + (p a).im * Real.cos (phase a y))) := funext him
  constructor
  · rw [hR]
    intro x hx
    have hterm (a : Lat d) : AnalyticAt ℝ (fun y =>
        (p a).re * Real.cos (phase a y) - (p a).im * Real.sin (phase a y)) x :=
      ((analyticAt_const (v := (p a).re)).fun_mul (hc x a)).fun_sub
        ((analyticAt_const (v := (p a).im)).fun_mul (hs x a))
    have hsum (U : Finset (Lat d)) : AnalyticAt ℝ (fun y => ∑ a ∈ U,
        ((p a).re * Real.cos (phase a y) - (p a).im * Real.sin (phase a y))) x := by
      induction U using Finset.induction_on with
      | empty => simpa using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := x))
      | @insert a U ha ih =>
        simpa only [Finset.sum_insert ha] using (hterm a).fun_add ih
    exact hsum S
  · rw [hI]
    intro x hx
    have hterm (a : Lat d) : AnalyticAt ℝ (fun y =>
        (p a).re * Real.sin (phase a y) + (p a).im * Real.cos (phase a y)) x :=
      ((analyticAt_const (v := (p a).re)).fun_mul (hs x a)).fun_add
        ((analyticAt_const (v := (p a).im)).fun_mul (hc x a))
    have hsum (U : Finset (Lat d)) : AnalyticAt ℝ (fun y => ∑ a ∈ U,
        ((p a).re * Real.sin (phase a y) + (p a).im * Real.cos (phase a y))) x := by
      induction U using Finset.induction_on with
      | empty => simpa using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := x))
      | @insert a U ha ih =>
        simpa only [Finset.sum_insert ha] using (hterm a).fun_add ih
    exact hsum S

/-- If a product of a continuous symbol and a finite Fourier polynomial vanishes,
    either the first symbol vanishes identically or the finite factor does. -/
theorem symbol_product_zero {d : ℕ} (S : Finset (Lat d)) (p : Lat d → ℂ)
    (hout : ∀ x, x ∉ S → p x = 0) (T : ContinuousMap (Tor d) ℂ)
    (hprod : ∀ k, T k * symbol p k = 0) : T = 0 ∨ p = 0 := by
  classical
  by_cases hT : T = 0
  · exact Or.inl hT
  right
  have hex : ∃ k, T k ≠ 0 := by
    by_contra h
    apply hT
    ext k : 1
    by_contra hk
    exact h ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨x, hx⟩ := lift_surjective k
  let U : Set (Fin d → ℝ) := {y | T (liftTorus y) ≠ 0}
  have hU : IsOpen U := by
    exact isClosed_singleton.isOpen_compl.preimage (T.continuous.comp lift_continuous)
  have hxU : x ∈ U := by
    change T (liftTorus x) ≠ 0
    rwa [hx]
  have hev : (fun y : Fin d → ℝ => symbol p (liftTorus y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (mul_eq_zero.mp (hprod (liftTorus y))).resolve_left hy
  have hR : (fun y : Fin d → ℝ => (symbol p (liftTorus y)).re) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev] with y hy
    change symbol p (liftTorus y) = 0 at hy
    simp [hy]
  have hI : (fun y : Fin d → ℝ => (symbol p (liftTorus y)).im) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev] with y hy
    change symbol p (liftTorus y) = 0 at hy
    simp [hy]
  obtain ⟨haR, haI⟩ := finite_symbol_analytic S p hout
  have hallR := haR.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x) hR
  have hallI := haI.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x) hI
  have hsym : symbol p = 0 := by
    ext k' : 1
    obtain ⟨y, hy⟩ := lift_surjective k'
    have hzr := hallR (Set.mem_univ y)
    have hzi := hallI (Set.mem_univ y)
    apply Complex.ext
    · simpa only [hy, Pi.zero_apply, ContinuousMap.zero_apply, Complex.zero_re] using hzr
    · simpa only [hy, Pi.zero_apply, ContinuousMap.zero_apply, Complex.zero_im] using hzi
  apply symbol_injective_zero p _ hsym
  apply summable_of_ne_finset_zero (s := S)
  intro a ha
  simp [hout a ha]

/-- Reindexing a Fourier series by an integer-lattice translation. -/
lemma translated_series {d : ℕ} (t : Lat d → ℂ)
    (ht : Summable (fun a => ‖t a‖)) (r : Lat d) (k : Tor d) :
    Summable (fun x => t (x-r) * mFourier x k) ∧
    (∑' x, t (x-r) * mFourier x k) = mFourier r k * symbol t k := by
  classical
  let e : Lat d ≃ Lat d :=
    { toFun := fun x => x+r
      invFun := fun x => x-r
      left_inv := fun x => add_sub_cancel_right x r
      right_inv := fun x => sub_add_cancel x r }
  have hs : Summable (fun x => t x * mFourier x k) := by
    have hh := (ContinuousMap.evalCLM ℂ k).hasSum (symbol_summable t ht).hasSum
    simpa [smul_eq_mul, Function.comp_def] using hh.summable
  have hfun (x : Lat d) : t (e x-r) * mFourier (e x) k =
      mFourier r k * (t x * mFourier x k) := by
    change t (x+r-r) * mFourier (x+r) k = _
    rw [add_sub_cancel_right, mFourier_add]
    ring
  constructor
  · apply (e.summable_iff).mp
    change Summable (fun x => t (e x-r) * mFourier (e x) k)
    simp_rw [hfun]
    exact hs.mul_left _
  · calc
      _ = ∑' x : Lat d, t (e x-r) * mFourier (e x) k :=
        (e.tsum_eq (fun x => t (x-r) * mFourier x k)).symm
      _ = ∑' x : Lat d, mFourier r k * (t x * mFourier x k) := tsum_congr hfun
      _ = _ := by rw [tsum_mul_left, symbol_apply t ht]

/-- No finite-support annihilator of a nonzero absolutely summable kernel. -/
theorem no_finite_annihilator {d : ℕ} (S : Finset (Lat d)) (p t : Lat d → ℂ)
    (hout : ∀ x, x ∉ S → p x = 0)
    (ht : Summable (fun a => ‖t a‖)) (htnz : t ≠ 0)
    (hz : ∀ y, ∑ r ∈ S, t (y-r)*p r = 0) : p = 0 := by
  classical
  have hprod (k : Tor d) : symbol t k * symbol p k = 0 := by
    rw [finite_symbol_apply S p hout, Finset.mul_sum]
    calc
      _ = ∑ r ∈ S, p r * (∑' x, t (x-r) * mFourier x k) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [(translated_series t ht r k).2]
        ring
      _ = ∑ r ∈ S, ∑' x, p r * (t (x-r) * mFourier x k) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [tsum_mul_left]
      _ = ∑' x, ∑ r ∈ S, p r * (t (x-r) * mFourier x k) := by
        rw [Summable.tsum_finsetSum (fun r hr => ((translated_series t ht r k).1).mul_left (p r))]
      _ = 0 := by
        apply (tsum_congr (g := fun _ : Lat d => (0 : ℂ)) ?_).trans tsum_zero
        intro x
        calc
          _ = (∑ r ∈ S, t (x-r)*p r) * mFourier x k := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro r hr
            ring
          _ = 0 := by rw [hz x, zero_mul]
  rcases symbol_product_zero S p hout (symbol t) hprod with hh | hh
  · exact False.elim (htnz (symbol_injective_zero t ht hh))
  · exact hh

/-- Complete no-CLS theorem for hopping of odd parity and a unique resonant layer. -/
theorem no_cls_unique_resonance {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (p : Lat d →+ ZMod 2)
    (t ψ : Lat d → ℂ) (W : ℤ → ℂ) (E : ℂ) (z0 : ℤ)
    (hS : S.Nonempty) (hnz : ∀ x ∈ S, ψ x ≠ 0)
    (hout : ∀ x, x ∉ S → ψ x = 0)
    (hodd : ∀ a, p a = 0 → t a = 0)
    (heig : CLSAudit.EigenOnSupport S t (fun x => W (l x)) ψ E)
    (hres : ∀ z, W z = E → z = z0)
    (ht : Summable (fun a => ‖t a‖)) (htnz : t ≠ 0) : False := by
  have hc := CLSAudit.unique_resonant_layer S l p t ψ W E z0 hS hnz hout hodd heig hres
  have hp := no_finite_annihilator S ψ t hout ht htnz hc.2
  obtain ⟨x,hx⟩ := hS
  exact hnz x hx (congrFun hp x)

/-- Complete injective-potential no-CLS theorem for Hermitian l1 hopping.
    A nonzero hopping away from the origin excludes a pure onsite shift. -/
theorem no_cls_injective_potential {d : ℕ} (S : Finset (Lat d))
    (l : Lat d →+ ℤ) (t ψ : Lat d → ℂ) (W : ℤ → ℂ) (E : ℂ)
    (hS : S.Nonempty) (hnz : ∀ x ∈ S, ψ x ≠ 0)
    (hout : ∀ x, x ∉ S → ψ x = 0)
    (hherm : ∀ a, star (t a) = t (-a))
    (hrealW : ∀ z, star (W z) = W z) (hrealE : star E = E)
    (hinj : Function.Injective W)
    (heig : CLSAudit.EigenOnSupport S t (fun x => W (l x)) ψ E)
    (ht : Summable (fun a => ‖t a‖)) (hhop : ∃ a, a ≠ 0 ∧ t a ≠ 0) : False := by
  classical
  obtain ⟨z, hl, hc⟩ := CLSAudit.hermitian_injective_layer S l t ψ W E hS hnz hout hherm hrealW hrealE hinj heig
  let δ : Lat d → ℂ := fun a => if a = 0 then E-W z else 0
  let u : Lat d → ℂ := fun a => t a - δ a
  have hδ : Summable (fun a => ‖δ a‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro a ha
    have ha' : a ≠ 0 := by simpa using ha
    simp [δ, ha']
  have hu : Summable (fun a => ‖u a‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => norm_sub_le _ _) (ht.add hδ)
  have hunz : u ≠ 0 := by
    obtain ⟨a,ha,hta⟩ := hhop
    intro hh
    exact hta (by simpa [u,δ,ha] using congrFun hh a)
  have hzero (y : Lat d) : ∑ r ∈ S, u (y-r)*ψ r = 0 := by
    have hterm (r : Lat d) : δ (y-r)*ψ r = if r = y then (E-W z)*ψ y else 0 := by
      by_cases h : r = y
      · simp [h,δ]
      · have hh : y-r ≠ 0 := fun h0 => h (sub_eq_zero.mp h0).symm
        simp [δ,hh,h]
    have hsum : (∑ r ∈ S, δ (y-r)*ψ r) = (E-W z)*ψ y := by
      simp_rw [hterm]
      by_cases hy : y ∈ S
      · rw [Finset.sum_eq_single_of_mem y hy]
        · simp
        · intro r hr hne
          simp [hne]
      · rw [Finset.sum_eq_zero]
        · simp [hout y hy]
        · intro r hr
          have hne : r ≠ y := fun h => hy (h ▸ hr)
          simp [hne]
    simp only [u, sub_mul, Finset.sum_sub_distrib, hc y, hsum, sub_self]
  have hp := no_finite_annihilator S ψ u hout hu hunz hzero
  obtain ⟨x,hx⟩ := hS
  exact hnz x hx (congrFun hp x)

#print axioms CLSFourier.finite_symbol_analytic
#print axioms CLSFourier.symbol_product_zero
#print axioms CLSFourier.translated_series
#print axioms CLSFourier.no_finite_annihilator
#print axioms CLSFourier.no_cls_unique_resonance
#print axioms CLSFourier.no_cls_injective_potential
end CLSFourier

/- Connectivity module included for one-file online verification. -/

open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

namespace CLSConnectivity

/-- Mass balance for a finite convolution equation, with an integer-valued
mask constant under every translation by a nonzero coefficient of t. -/
theorem masked_mass {G : Type*} [AddCommGroup G]
    (B C : Finset G) (D N m : G → ℤ) (t : G → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hout : ∀ x ∉ C, N x = 0)
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (N x : ℂ))
    (hm : ∀ x b, t x ≠ 0 → m (x+b) = m b) :
    ((∑ b ∈ B, D b * m b : ℤ) : ℂ) * (∑' x, t x) =
      ((∑ b ∈ C, N b * m b : ℤ) : ℂ) := by
  classical
  have ht' : Summable t := ht.of_norm_bounded (fun _ => le_rfl)
  have hshift (b : G) :
      Summable (fun x => (m x : ℂ) * t (x-b)) ∧
      (∑' x, (m x : ℂ) * t (x-b)) = (m b : ℂ) * (∑' x, t x) := by
    let e : G ≃ G :=
      { toFun := fun x => x+b
        invFun := fun x => x-b
        left_inv := fun x => add_sub_cancel_right x b
        right_inv := fun x => sub_add_cancel x b }
    have he (x : G) : (m (e x) : ℂ) * t (e x-b) = (m b : ℂ) * t x := by
      change (m (x+b) : ℂ) * t (x+b-b) = _
      rw [add_sub_cancel_right]
      by_cases h : t x = 0
      · simp [h]
      · rw [hm x b h]
    constructor
    · apply e.summable_iff.mp
      change Summable (fun x => (m (e x) : ℂ) * t (e x-b))
      simp_rw [he]
      exact ht'.mul_left _
    · calc
        _ = ∑' x, (m (e x) : ℂ) * t (e x-b) :=
          (e.tsum_eq (fun x => (m x : ℂ) * t (x-b))).symm
        _ = ∑' x, (m b : ℂ) * t x := tsum_congr he
        _ = _ := tsum_mul_left
  push_cast
  calc
    (∑ b ∈ B, (D b : ℂ) * (m b : ℂ)) * (∑' x, t x) =
        ∑ b ∈ B, (D b : ℂ) * ((m b : ℂ) * (∑' x, t x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ∑ b ∈ B, ∑' x, (D b : ℂ) * ((m x : ℂ) * t (x-b)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [tsum_mul_left, (hshift b).2]
    _ = ∑' x, ∑ b ∈ B, (D b : ℂ) * ((m x : ℂ) * t (x-b)) := by
      rw [Summable.tsum_finsetSum (fun b hb => ((hshift b).1).mul_left (D b : ℂ))]
    _ = ∑' x, (N x : ℂ) * (m x : ℂ) := by
      apply tsum_congr
      intro x
      rw [← hker x, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ∑ b ∈ C, (N b : ℂ) * (m b : ℂ) := by
      apply tsum_eq_sum (s := C)
      intro x hx
      simp [hout x hx]

abbrev Site := ℤ × ℤ
def offSites : Finset Site := {(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (0, -2), (0, -1), (0, 1), (0, 2), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2)}
def numSites : Finset Site := {(-1, -1), (-1, 0), (-1, 1), (1, -1), (1, 0), (1, 1)}
def d0 : ℤ := 999920006
def offTable (x : Site) : ℤ :=
  if x = (-2, -2) ∨ x = (-2, 2) ∨ x = (0, -2) ∨ x = (0, 2) ∨ x = (2, -2) ∨ x = (2, 2) then 1 else
  if x = (-2, -1) ∨ x = (-2, 1) ∨ x = (0, -1) ∨ x = (0, 1) ∨ x = (2, -1) ∨ x = (2, 1) then 39996 else
  if x = (-2, 0) ∨ x = (2, 0) then 399920006 else
  0
def numTable (x : Site) : ℤ :=
  if x = (-1, -1) ∨ x = (-1, 1) ∨ x = (1, -1) ∨ x = (1, 1) then 20000 else
  if x = (-1, 0) ∨ x = (1, 0) then 399960000 else
  0

def di (x : Site) : ℤ := if x ∈ offSites then offTable x else 0
def ni (x : Site) : ℤ := if x ∈ numSites then numTable x else 0

def B : Finset Site := insert 0 offSites

def D (x : Site) : ℤ := if x = 0 then d0 else di x

lemma not_mem_off_zero : (0 : Site) ∉ offSites := by decide
lemma sumD : ∑ x ∈ B, D x = 1800000000 := by decide
lemma sumN : ∑ x ∈ numSites, ni x = 800000000 := by decide
lemma Dnonneg : ∀ x ∈ B, 0 ≤ D x := by decide
lemma Nnonneg : ∀ x ∈ numSites, 0 ≤ ni x := by decide
lemma num_center : ∀ x ∈ numSites, x.2 = 0 → x = (1,0) ∨ x = (-1,0) := by decide
lemma smallN : (∑ x ∈ numSites, if x.2 = 0 then 0 else ni x) = 80000 := by decide
lemma zero_mem_B : (0 : Site) ∈ B := by decide


lemma sum_offSites_explicit (f : Site → ℤ) :
    (∑ x ∈ offSites, f x) =
      f (-2,-2) + f (-2,-1) + f (-2,0) + f (-2,1) + f (-2,2) +
      f (0,-2) + f (0,-1) + f (0,1) + f (0,2) +
      f (2,-2) + f (2,-1) + f (2,0) + f (2,1) + f (2,2) := by
  classical
  simp [offSites, Finset.sum_insert] <;> ac_rfl

lemma sum_numSites_explicit (f : Site → ℤ) :
    (∑ x ∈ numSites, f x) =
      f (-1,-1) + f (-1,0) + f (-1,1) +
      f (1,-1) + f (1,0) + f (1,1) := by
  classical
  simp [numSites, Finset.sum_insert] <;> ac_rfl

lemma mask_equation (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ))
    (m : Site → ℤ) (hm : ∀ x b, t x ≠ 0 → m (x+b) = m b) :
    9 * (∑ b ∈ numSites, ni b * m b) = 4 * (∑ b ∈ B, D b * m b) := by
  have hout : ∀ x ∉ numSites, ni x = 0 := by
    intro x hx
    simp [ni, hx]
  have htotal := masked_mass B numSites D ni (fun _ => 1) t ht hout hker (fun _ _ _ => rfl)
  simp only [mul_one, sumD, sumN] at htotal
  have hM : (∑' x, t x) = (4/9 : ℂ) := by
    norm_num at htotal
    linear_combination htotal / 1800000000
  have h := masked_mass B numSites D ni m t ht hout hker hm
  rw [hM] at h
  have he : (9 : ℂ) * ((∑ b ∈ numSites, ni b * m b : ℤ) : ℂ) =
      4 * ((∑ b ∈ B, D b * m b : ℤ) : ℂ) := by
    linear_combination -9*h
  exact_mod_cast he

noncomputable def mask (H : AddSubgroup Site) (v x : Site) : ℤ := by
  classical
  exact if x-v ∈ H then 1 else 0

lemma mask_nonneg (H : AddSubgroup Site) (v x : Site) : 0 ≤ mask H v x := by
  unfold mask
  split <;> omega

lemma mask_le_one (H : AddSubgroup Site) (v x : Site) : mask H v x ≤ 1 := by
  unfold mask
  split <;> omega

lemma mask_invariant (H : AddSubgroup Site) (v x b : Site) (hx : x ∈ H) :
    mask H v (x+b) = mask H v b := by
  classical
  have he : x+b-v = x+(b-v) := by abel
  have hh : x+b-v ∈ H ↔ b-v ∈ H := by
    rw [he]
    constructor
    · intro h
      have h' := H.sub_mem h hx
      have he' : x + (b-v) - x = b-v := by abel
      rwa [he'] at h'
    · exact H.add_mem hx
  change (if x+b-v ∈ H then (1 : ℤ) else 0) =
    (if b-v ∈ H then 1 else 0)
  rw [hh]

/-- A proper subgroup containing the hopping support cannot satisfy the exact
integer denominator equation. This is a connectivity certificate, not a
claim that a specific pair of nearest-neighbor coefficients is nonzero. -/
theorem subgroup_full (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ))
    (H : AddSubgroup Site) (hH : ∀ x, t x ≠ 0 → x ∈ H) : H = ⊤ := by
  classical
  have hmass (v : Site) := mask_equation t ht hker (mask H v)
    (fun x b hx => mask_invariant H v x b (hH x hx))
  have hfirst : ((1,0) : Site) ∈ H := by
    by_contra hno
    have hneg : ((-1,0) : Site) ∉ H := by
      intro h
      apply hno
      have hh := H.neg_mem h
      simpa using hh
    have hd : d0 ≤ ∑ x ∈ B, D x * mask H 0 x := by
      have hz : D 0 * mask H 0 0 = d0 := by simp [D,mask]
      rw [← hz]
      apply Finset.single_le_sum (f := fun x => D x * mask H 0 x) _ zero_mem_B
      intro x hx
      exact mul_nonneg (Dnonneg x hx) (mask_nonneg H 0 x)
    have hn : (∑ x ∈ numSites, ni x * mask H 0 x) ≤ 80000 := by
      rw [← smallN]
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : x.2 = 0
      · have hm0 : mask H 0 x = 0 := by
          rcases num_center x hx h0 with he | he
          · simp [he, mask, hno]
          · simp [he, mask, hneg]
        simp [h0, hm0]
      · rw [if_neg h0]
        calc
          _ ≤ ni x * 1 := mul_le_mul_of_nonneg_left (mask_le_one H 0 x) (Nnonneg x hx)
          _ = _ := mul_one _
    have h := hmass 0
    norm_num [d0] at hd
    omega
  have hhorizontal (z : ℤ) : ((z,0) : Site) ∈ H := by
    have hh := H.zsmul_mem hfirst z
    simpa using hh
  have hmrow (v x : Site) : mask H v x = mask H v (0,x.2) := by
    have hh := mask_invariant H v (x.1,0) (0,x.2) (hhorizontal x.1)
    simpa using hh
  have hsecond : ((0,1) : Site) ∈ H := by
    by_contra hno
    let m : Site → ℤ := mask H (0,1)
    let w : ℤ → ℤ := fun j => m (0,j)
    have hneg : ((0,-1) : Site) ∉ H := by
      intro h
      have hpos : ((0,1) : Site) ∈ H := by
        have hh := H.neg_mem h
        simpa using hh
      exact hno hpos
    have hw0 : w 0 = 0 := by
      dsimp [w,m]
      unfold mask
      have he : ((0,0) : Site) - (0,1) = (0,-1) := by decide
      rw [he]
      simp [hneg]
    have hw1 : w 1 = 1 := by
      dsimp [w,m]
      unfold mask
      have he : ((0,1) : Site) - (0,1) = (0,0) := by decide
      rw [he]
      have hz : ((0,0) : Site) ∈ H := by
        change (0 : Site) ∈ H
        exact H.zero_mem
      simp [hz]
    have hwneg (j : ℤ) : 0 ≤ w j := mask_nonneg H (0,1) (0,j)
    have hwle (j : ℤ) : w j ≤ 1 := mask_le_one H (0,1) (0,j)
    have hD : (∑ x ∈ B, D x * m x) =
        1799760018 * w 0 + 119988 * (w (-1) + w 1) + 3 * (w (-2) + w 2) := by
      calc
        _ = ∑ x ∈ B, D x * w x.2 := by
          apply Finset.sum_congr rfl
          intro x hx
          exact congrArg (D x * ·) (hmrow (0,1) x)
        _ = _ := by
          rw [show B = insert (0 : Site) offSites by rfl]
          rw [Finset.sum_insert not_mem_off_zero]
          rw [sum_offSites_explicit]
          simp [D, d0, di, offTable, offSites]
          ring_nf
    have hN : (∑ x ∈ numSites, ni x * m x) =
        799920000 * w 0 + 40000 * (w (-1) + w 1) := by
      calc
        _ = ∑ x ∈ numSites, ni x * w x.2 := by
          apply Finset.sum_congr rfl
          intro x hx
          exact congrArg (ni x * ·) (hmrow (0,1) x)
        _ = _ := by
          rw [sum_numSites_explicit]
          simp [ni, numTable, numSites]
          ring_nf
    have h : 9 * (∑ x ∈ numSites, ni x * m x) = 4 * (∑ x ∈ B, D x * m x) := hmass (0,1)
    rw [hD,hN,hw0,hw1] at h
    have h1 := hwneg (-1)
    have h2 := hwneg (-2)
    have h3 := hwneg 2
    have h4 := hwle (-1)
    have h5 := hwle (-2)
    have h6 := hwle 2
    omega
  apply top_unique
  intro x hx
  have h := H.zsmul_mem hsecond x.2
  have h' := H.add_mem (hhorizontal x.1) h
  simpa using h'

/-- Algebraic connectivity: the additive subgroup generated by all nonzero
hoppings is all of Z² (Hermitian hopping gives an undirected connected graph). -/
theorem support_generates (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ)) :
    AddSubgroup.closure {x | t x ≠ 0} = ⊤ := by
  apply subgroup_full t ht hker
  intro x hx
  exact AddSubgroup.subset_closure hx

/-- Connect the split denominator equation in the constructed witness to the
    finite full-denominator sum used in the connectivity proof. -/
lemma full_denominator (t : Site → ℂ)
    (hker : ∀ x, (d0 : ℂ) * t x +
      (∑ b ∈ offSites, (di b : ℂ) * t (x-b)) = (ni x : ℂ)) :
    ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ) := by
  intro x
  unfold B
  rw [Finset.sum_insert not_mem_off_zero]
  have hh : (∑ b ∈ offSites, (D b : ℂ) * t (x-b)) =
      ∑ b ∈ offSites, (di b : ℂ) * t (x-b) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hne : b ≠ 0 := by
      intro he
      exact not_mem_off_zero (he ▸ hb)
    simp [D, hne]
  rw [hh]
  simp only [D, if_pos rfl, sub_zero]
  exact hker x

theorem denominator_support_generates (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, (d0 : ℂ) * t x +
      (∑ b ∈ offSites, (di b : ℂ) * t (x-b)) = (ni x : ℂ)) :
    AddSubgroup.closure {x | t x ≠ 0} = ⊤ :=
  support_generates t ht (full_denominator t hker)

#print axioms CLSConnectivity.denominator_support_generates
#print axioms CLSConnectivity.masked_mass
#print axioms CLSConnectivity.mask_equation
#print axioms CLSConnectivity.subgroup_full
#print axioms CLSConnectivity.support_generates
end CLSConnectivity

/- Integrated theorem included for one-file online verification. -/

open scoped BigOperators

namespace CLSRelease

/--
The integrated release theorem:
a 35-site compactly supported zero-energy eigenstate exists for a
Hermitian, odd-displacement, absolutely summable infinite-range hopping
kernel, and the support of that hopping kernel generates all of Z².
-/
theorem connected_35_site_counterexample :
    ∃ t : ℤ × ℤ → ℂ,
      Summable (fun x => ‖t x‖) ∧
      (¬ ∃ B : Finset (ℤ × ℤ), ∀ x, t x ≠ 0 → x ∈ B) ∧
      t ≠ 0 ∧
      (∀ x, x.1 % 2 = 0 → t x = 0) ∧
      (∀ x, star (t x) = t (-x)) ∧
      CLSAudit.EigenOnSupport CLS35.support35 t CLS35.V CLS35.ψ 0 ∧
      (∀ x, CLS35.ψ x ≠ 0 ↔ x ∈ CLS35.support35) ∧
      CLS35.support35.card = 35 ∧
      AddSubgroup.closure {x : ℤ × ℤ | t x ≠ 0} = ⊤ := by
  obtain ⟨t, htnz, hbound, hker, hparity, hhermitian, heigen, hsupport, hcard⟩ :=
    CLS35.physical_pointwise_counterexample

  have hsum : Summable (fun x : ℤ × ℤ => ‖t x‖) :=
    CLS35.denominator_summable t hbound hker

  have hinfinite :
      ¬ ∃ B : Finset (ℤ × ℤ), ∀ x, t x ≠ 0 → x ∈ B :=
    CLS35.denominator_infinite_support t hbound hker

  -- The two modules contain duplicate definitions of the same integer
  -- denominator tables. Record their definitional equality explicitly;
  -- do not unfold both tables independently inside `simp`.
  have hsites : CLS35.offSites = CLSConnectivity.offSites := rfl
  have hd0 : CLS35.d0 = CLSConnectivity.d0 := rfl
  have hdi : CLS35.di = CLSConnectivity.di := rfl
  have hni : CLS35.ni = CLSConnectivity.ni := rfl

  have hkerConn :
      ∀ x : ℤ × ℤ,
        (CLSConnectivity.d0 : ℂ) * t x +
          (∑ b ∈ CLSConnectivity.offSites,
            (CLSConnectivity.di b : ℂ) * t (x - b)) =
          (CLSConnectivity.ni x : ℂ) := by
    intro x
    have hcore :
        (CLS35.d0 : ℂ) * t x +
          (∑ b ∈ CLS35.offSites,
            (CLS35.di b : ℂ) * t (x - b)) =
          (CLS35.ni x : ℂ) := by
      simpa [CLSKernel.conv, CLS35.d, CLS35.n] using hker x
    simpa only [hsites, hd0, hdi, hni] using hcore

  have hconnected :
      AddSubgroup.closure {x : ℤ × ℤ | t x ≠ 0} = ⊤ :=
    CLSConnectivity.denominator_support_generates t hsum hkerConn

  exact ⟨t, hsum, hinfinite, htnz, hparity, hhermitian,
    heigen, hsupport, hcard, hconnected⟩

#print axioms CLSRelease.connected_35_site_counterexample

end CLSRelease

/- Complete declaration audit included for one-file online verification. -/

/-!
A compact audit of the main declarations. Inspect the output for `sorryAx`
or unexpected project-specific axioms. The expected Lean foundations
(propext, Classical.choice, Quot.sound) are not project assumptions.
-/

#print axioms NoCLS.no_compact_eigenstate
#print axioms CLSAudit.extremal_lock
#print axioms CLSAudit.unique_max_lock
#print axioms CLSAudit.layer_extremes_resonant
#print axioms CLSAudit.unique_resonant_layer
#print axioms CLSAudit.hermitian_injective_layer
#print axioms CLSKernel.neumann_kernel_l1
#print axioms CLS35.residual_all
#print axioms CLS35.full_space_eigenstate
#print axioms CLS35.physical_pointwise_counterexample
#print axioms CLS35.denominator_infinite_support
#print axioms CLS35.absolutely_summable_infinite_range_counterexample
#print axioms CLSFourier.symbol_injective_zero
#print axioms CLSFourier.no_finite_annihilator
#print axioms CLSFourier.no_cls_unique_resonance
#print axioms CLSFourier.no_cls_injective_potential
#print axioms CLSConnectivity.masked_mass
#print axioms CLSConnectivity.subgroup_full
#print axioms CLSConnectivity.support_generates
#print axioms CLSConnectivity.denominator_support_generates
#print axioms CLSRelease.connected_35_site_counterexample
