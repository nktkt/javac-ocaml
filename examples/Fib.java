class Fib {
  static int fib(int n) {
    int a = 0;
    int b = 1;
    int i = 0;
    while (i < n) {
      int t = a + b;
      a = b;
      b = t;
      i = i + 1;
    }
    return a;
  }
  public static void main(String[] args) {
    int i = 0;
    while (i < 15) {
      System.out.println(fib(i));
      i = i + 1;
    }
  }
}
