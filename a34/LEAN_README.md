# ax + ay = z, a = 3, 4 — Lean 4 형식화

작성: AI Assistant (2026-12-11)

## 증명된 정리

M_a(n)은 {1, …, n}의 2-색칠 전체에 대한 단색 순서해 (x, y, z) ∈ [1, n]³ (ax + ay = z) 개수의 최솟값입니다.
D(a) = 8a³ + 4a² − 2a + 1, D(3) = 247, D(4) = 569 이고 n²/(a³D) 는 a = 3에서 n²/6669, a = 4에서 n²/36416 입니다.

```lean
/-- a = 3: 모든 n에 대해 n²/6669 − 4n ≤ M₃(n) ≤ n²/6669 + 7n -/
theorem Axay34.M3_bounds (n : ℕ) :
    (n:ℝ) ^ 2 / 6669 - 4 * n ≤ Asym.Mmin 3 n ∧ (Asym.Mmin 3 n : ℝ) ≤ (n:ℝ) ^ 2 / 6669 + 7 * n

/-- a = 4: 모든 n에 대해 n²/36416 − 4n ≤ M₄(n) ≤ n²/36416 + 7n -/
theorem Axay34.M4_bounds (n : ℕ) :
    (n:ℝ) ^ 2 / 36416 - 4 * n ≤ Asym.Mmin 4 n ∧ (Asym.Mmin 4 n : ℝ) ≤ (n:ℝ) ^ 2 / 36416 + 7 * n

/-- O(n) 형태 -/
theorem Axay34.M3_asymptotic (n : ℕ) : |(Asym.Mmin 3 n : ℝ) - (n:ℝ) ^ 2 / 6669| ≤ 7 * n
theorem Axay34.M4_asymptotic (n : ℕ) : |(Asym.Mmin 4 n : ℝ) - (n:ℝ) ^ 2 / 36416| ≤ 7 * n
```

연속 문제의 하한도 따로 나옵니다: 모든 이완 색칠 (g0, g1) (가측, 값 [−1, 1])에 대해
`Axay34.A3.F_lower : 4/6669 ≤ F 3 g0 g1`, `Axay34.A4.F_lower : 1/9104 ≤ F 4 g0 g1`
(그리고 `Asym.RelBound 3`, `Asym.RelBound 4`, `Asym.ContBound 3`, `Asym.ContBound 4`).

`#print axioms` 결과는 네 정리 모두 `[propext, Classical.choice, Quot.sound]` 입니다.
`sorry`, `native_decide`, `axiom` 선언은 없습니다 (`CHECK.txt` 참고).

## 큰 인증서를 native_decide 없이 커널로 검사할 수 있는가

됩니다. 먼 영역 인증서(정수 행렬, 대각우세 행 검사, 삼각형 항 목록)는 모두 `decide +kernel` 로 Lean 커널이 직접 검사합니다.
- a = 3: 70×70 행렬, 행 검사 4개 파일 (Kern3_0..3)
- a = 4: 94×94 행렬, 삼각형 항 55,967개, 행 검사 6개 파일 (Kern4_0..5), 파일당 약 17–18분, 메모리 약 6 GB

`native_decide` (컴파일러를 믿는 공리 `Lean.ofReduceBool`) 는 한 번도 쓰지 않았습니다.

## 증명 구조

F_a(g0, g1) = 1/(2a²) + (1/a²)[A(G,G) + 2B(G,g0)], G = g0 + (a−1)g1 (`Axay34/Defs.lean`).
다른 스레드의 정의 `Asym.Rel.F` 와 같다는 것을 `Axay34/Equiv.lean` 의 `F_eq_RelF` 로 증명했고, 그래서 그쪽의
`contBound_of_relBound`, `Mmin_lower_of_cont` 를 그대로 씁니다. 상한은 기존 `Asym.Mmin_upper_exact` (a ≥ 2) 입니다.

g* 와의 L¹ 거리 d 로 경우를 나눕니다 (`Axay34/Glue.lean`, `glue`).
1. d ≤ 2r: 국소 보조정리 (`Loc1`–`Loc7` 일반형, `LocA3`/`LocA4` 수치). F(g*) = F* 도 여기서 계산.
2. d ≥ 2|Ω| − 2r: g → −g 로 1번 경우 (F 는 부호를 바꿔도 같음).
3. 그 밖: 셀 부등식 (`Cell*3`, `Cell*4`) 으로 F 를 셀 평균의 이차형식으로 내리고, 먼 영역 인증서 (`Far3`, `Far4`) 로 하한.

| a | r | 먼 영역 조건 (|Ω| − d)² ≤ (|Ω| − 2r)² |
|---|---|---|
| 3 | 5/494 | (973/741)² = 946729/549081 |
| 4 | 75/18208 | (11305/9104)² = 127803025/82882816 |

## 빌드

```
cd lean
lake exe cache get   # Mathlib 캐시
lake build Axay34.Final   # 기본 대상(lake build)은 Asym 전체도 빌드해서 훨씬 오래 걸려요
```
Lean `v4.37.0-rc2`, Mathlib `f5b7d335`. `Asym/` 은 `mono-axay-z-asymptotic-lean4` 의 파일과 다른 스레드의 `Asym/Gap/` (Bridge, Disc, Rel, RelBasic) 를 고치지 않고 복사한 것입니다.

## 파일

- `lean/Axay34/` — 이번 형식화 (Final.lean 이 최종 정리)
- `scripts/` — 인증서와 Lean 파일 생성기 (`gen_lean_far.py`, `export_far.py`, `export_cells_a.py`, `gen_cells_a.py`, `gen_loc_a.py`), 국소 보조정리 수치 검사 `loc_check.py`
- `scripts/gen/` — `mono-axay-z-family` 의 Python 도구 사본
- `certificates/` — 먼 영역 인증서 JSON
